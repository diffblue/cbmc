"""Benchmark runner and flamegraph generation."""

import os
import re
import resource
import signal
import statistics
import subprocess
import time
from pathlib import Path

from .utils import info, ok, output_tail, run_perf_script, warn

# DWARF stack dump size: 16384 bytes captures ~91% of full call stacks
# while producing 73% smaller perf.data files than the default 65528.
# Empirically validated: max stack depth 57 vs 54 at full size.
DWARF_STACK_SIZE = 16384

# Default for profile_cbmc.py's --timeout, in seconds.
DEFAULT_TIMEOUT = 300

# Sampling frequency for perf record. For benchmarks that are expected to
# run long (large timeout), DWARF stack recording at 997 Hz produces
# multi-GB perf.data files and enough recording overhead that the benchmark
# itself may no longer finish within the timeout. 297 Hz still yields plenty
# of samples on runs of a minute or more. A --timeout above
# LONG_RUN_TIMEOUT_THRESHOLD selects SAMPLING_FREQ_LONG, so the default
# --timeout keeps SAMPLING_FREQ.
SAMPLING_FREQ = 997
SAMPLING_FREQ_LONG = 297
LONG_RUN_TIMEOUT_THRESHOLD = DEFAULT_TIMEOUT

# Time limits, in seconds, for post-processing a recording, and the time that
# perf record gets to write its data after being interrupted by the timeout.
PERF_REPORT_TIMEOUT = 300
PERF_SCRIPT_TIMEOUT = 120
INTERRUPT_GRACE_PERIOD = 60

_perf_event_cache = None


_address_space_clamp_warned = False


def _address_space_limits(memory_mb):
    """Compute the (soft, hard) RLIMIT_AS pair for the perf-record subprocess.

    Only the soft limit is lowered. The hard limit is left untouched: raising
    it requires privilege, so attempting to set it to RLIM_INFINITY fails
    whenever the calling shell already imposed a finite hard limit (e.g. via
    `ulimit -v`). For the same reason the soft limit is clamped to the
    existing hard limit, which the child inherits from this process."""
    global _address_space_clamp_warned
    soft = memory_mb * 1024 * 1024
    hard = resource.getrlimit(resource.RLIMIT_AS)[1]
    if hard != resource.RLIM_INFINITY and hard < soft:
        if not _address_space_clamp_warned:
            warn(f"Requested memory limit of {memory_mb} MiB exceeds the "
                 f"inherited hard limit of {hard // (1024 * 1024)} MiB; "
                 f"using the latter")
            _address_space_clamp_warned = True
        soft = hard
    return soft, hard


def _detect_perf_event():
    """Detect whether hardware cycles counter is available, fall back to
    cpu-clock software event (for CI containers/VMs without PMU access).
    Both give equivalent function-level profiling results at the sampling
    frequencies used here (see sampling_frequency)."""
    global _perf_event_cache
    if _perf_event_cache is not None:
        return _perf_event_cache
    try:
        r = subprocess.run(
            ["perf", "record", "-e", "cycles", "-o", "/dev/null", "--",
             "true"],
            capture_output=True, timeout=5)
        if r.returncode == 0:
            _perf_event_cache = "cycles"
        else:
            _perf_event_cache = "cpu-clock"
    except (subprocess.TimeoutExpired, FileNotFoundError):
        _perf_event_cache = "cpu-clock"
    return _perf_event_cache


def compile_to_goto_binary(cbmc, source_file, output_dir):
    """Compile a C/C++ source file to a goto binary using goto-cc.

    Returns the path to the goto binary, or None if goto-cc is not available
    or compilation fails (in which case CBMC will parse the source directly).
    """
    goto_cc = Path(cbmc).parent / "goto-cc"
    if not goto_cc.is_file():
        return None

    gb_path = output_dir / (Path(source_file).stem + ".gb")
    try:
        subprocess.run(
            [str(goto_cc), "-o", str(gb_path), source_file],
            capture_output=True, check=True, timeout=60)
        return gb_path
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        return None


def sampling_frequency(timeout):
    """The sampling frequency for a benchmark run with the given timeout."""
    if timeout > LONG_RUN_TIMEOUT_THRESHOLD:
        return SAMPLING_FREQ_LONG
    return SAMPLING_FREQ


def _record(perf_cmd, timeout, limits):
    """Run perf record, and stop it if it exceeds the timeout.

    On timeout, perf record gets SIGINT, so that it terminates the benchmark
    and writes a usable perf.data for the part that ran. Only if it does not
    finish within INTERRUPT_GRACE_PERIOD is its whole process group killed,
    so that no benchmark process outlives the run. (Killing just perf record
    leaves a perf.data without samples, and the benchmark running.)

    Returns (output, elapsed, timed_out), where output is everything the
    benchmark and perf printed, also when the timeout was hit."""
    start = time.monotonic()
    proc = subprocess.Popen(
        perf_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        start_new_session=True,
        preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, limits))
    timed_out = False
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        proc.send_signal(signal.SIGINT)
        try:
            stdout, stderr = proc.communicate(timeout=INTERRUPT_GRACE_PERIOD)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            stdout, stderr = proc.communicate()
    return stdout + stderr, time.monotonic() - start, timed_out


def _perf_report(perf_data, bench_dir):
    """Run perf report on perf_data, keeping its output in bench_dir.

    Returns (report, problem), where problem describes why the report may be
    empty or incomplete (or is None)."""
    # --no-inline: the flat lines parsed below need no inlined-frame
    # resolution, and resolving them makes perf report spawn addr2line
    # processes that have been observed to hang indefinitely on stale
    # ~/.debug build-id cache entries. The timeout is a second line of defence
    # against such hangs; without it a stuck perf report stalls the whole
    # profiling run without any indication of what went wrong.
    try:
        report = subprocess.run(
            ["perf", "report", "-i", str(perf_data), "--stdio", "--no-inline",
             "--no-children", "--percent-limit", "0.5", "-n"],
            capture_output=True, text=True, timeout=PERF_REPORT_TIMEOUT)
    except subprocess.TimeoutExpired:
        (bench_dir / "perf-report.txt").write_text("")
        return "", f"perf report timed out after {PERF_REPORT_TIMEOUT}s"
    (bench_dir / "perf-report.txt").write_text(report.stdout)
    (bench_dir / "perf-report.stderr.txt").write_text(report.stderr)
    if report.returncode != 0:
        return report.stdout, (f"perf report failed (exit {report.returncode}):"
                               f" {output_tail(report.stderr)}")
    # perf report exits 0 also when it could not process the recording, for
    # example when perf record was killed; the reason is only on stderr.
    return report.stdout, None


def parse_perf_report(text):
    """The functions listed in the flat output of perf report --stdio -n."""
    functions = []
    for line in text.splitlines():
        m = re.match(r'\s+([\d.]+)%\s+(\d+)\s+\S+\s+(\S+)\s+\[.\]\s+(.*)', line)
        if m:
            functions.append({
                "pct": float(m.group(1)),
                "samples": int(m.group(2)),
                "module": m.group(3),
                "symbol": m.group(4),
            })
    return functions


def parse_cbmc_timings(text):
    """The run times and sizes that CBMC prints with --verbosity 8."""
    timings = {}
    for line in text.splitlines():
        m = re.match(r'Runtime (\w[\w\s-]*\w): ([\d.e+-]+)s', line)
        if m:
            timings[m.group(1)] = float(m.group(2))
        m = re.match(r'size of program expression: (\d+) steps', line)
        if m:
            timings["program_steps"] = int(m.group(1))
        m = re.match(r'(?:simple )?slicing removed (\d+) assignments', line)
        if m:
            timings["sliced_assignments"] = int(m.group(1))
    return timings


def run_benchmark(cbmc, bench, output_dir, timeout, memory_mb, skip_solver):
    """Run perf on a single benchmark. Returns parsed results dict."""
    name = bench["name"]
    bench_dir = output_dir / name
    bench_dir.mkdir(parents=True, exist_ok=True)

    # Pre-compile C/C++ sources to goto binaries for more stable measurements
    input_file = bench["file"]
    if Path(input_file).suffix in (".c", ".cpp", ".cc", ".h"):
        gb = compile_to_goto_binary(cbmc, input_file, bench_dir)
        if gb:
            input_file = str(gb)

    cmd = [str(cbmc), input_file] + bench.get("args", [])
    if skip_solver:
        if not any(a in cmd for a in ("--dimacs", "--smt2", "--show-vcc")):
            cmd += ["--dimacs", "--outfile", "/dev/null"]
    # --verbosity 8 == M_STATISTICS (see src/util/message.h); captures the
    # `Runtime ...` lines parsed below without enabling M_DEBUG=10, which
    # dumps every SSA step via SSA_stept::output and distorts the profile.
    cmd += ["--verbosity", "8"]

    perf_data = bench_dir / "perf.data"
    cbmc_output = bench_dir / "cbmc_output.txt"

    # Try hardware cycles counter first (more precise); fall back to
    # cpu-clock software event if hardware PMU is unavailable (e.g., in
    # CI containers/VMs).
    perf_event = _detect_perf_event()

    freq = sampling_frequency(timeout)
    info(f"[{name}] Recording at {freq} Hz: {' '.join(cmd)}")

    # --no-buildid: skip build-id collection when recording. Results are
    # analyzed in place immediately (binaries referenced by path), and
    # build-id post-processing has been observed to hang perf record for
    # minutes after the benchmark completed when ~/.debug contains stale
    # cache entries, running the enclosing timeout out.
    perf_cmd = [
        "perf", "record", "--no-buildid", "-g",
        "--call-graph", f"dwarf,{DWARF_STACK_SIZE}",
        "-F", str(freq),
        "-e", perf_event,
        "-o", str(perf_data), "--"] + cmd

    # Compute the limits here rather than in preexec_fn: any output there
    # would end up in the captured output, and exceptions abort the child.
    limits = _address_space_limits(memory_mb)

    cbmc_stdout, elapsed, timed_out = _record(perf_cmd, timeout, limits)
    cbmc_output.write_text(cbmc_stdout)

    if timed_out:
        warn(f"[{name}] Stopped by the {timeout}s timeout: the benchmark did "
             f"not finish, so its profile and timings only cover the part "
             f"that ran. Increase --timeout (above {LONG_RUN_TIMEOUT_THRESHOLD}"
             f"s, samples are taken at {SAMPLING_FREQ_LONG} Hz) or use a "
             f"smaller benchmark.")

    if not perf_data.is_file():
        warn(f"[{name}] No perf data collected")
        return None

    size_kib = perf_data.stat().st_size // 1024
    (warn if timed_out else ok)(
        f"[{name}] perf data: {perf_data} ({size_kib}K, {elapsed:.1f}s)")

    report_stdout, report_problem = _perf_report(perf_data, bench_dir)
    if report_problem:
        warn(f"[{name}] {report_problem}; no hotspot data for this benchmark")

    functions = parse_perf_report(report_stdout)
    if not functions and not report_problem:
        # perf.data exists but yielded no usable samples. Without this
        # warning such a run is indistinguishable from a genuinely short
        # benchmark in the final report.
        stderr_txt = bench_dir / "perf-report.stderr.txt"
        stderr = stderr_txt.read_text() if stderr_txt.is_file() else ""
        reason = (f": perf report said: {output_tail(stderr)}" if stderr.strip()
                  else "; the benchmark may be too short")
        warn(f"[{name}] perf.data ({size_kib}K) yielded no parsed "
             f"samples{reason}")

    # Parse CBMC timing from verbose output. After a timeout, this covers the
    # phases that CBMC completed.
    timings = parse_cbmc_timings(cbmc_stdout)

    # The regexes in parse_cbmc_timings are coupled to what CBMC currently
    # emits via log.statistics() / log.status(). If a future change reroutes
    # a timing line to log.progress() or log.debug(), or renames a prefix,
    # they would silently drop everything. Surface that loudly when the run
    # completed but nothing was parsed, so a maintainer notices and updates
    # the parser.
    if not timed_out and cbmc_stdout and not timings:
        warn(f"[{name}] No timing lines parsed from CBMC output; "
             f"the regexes in parse_cbmc_timings may have drifted from "
             f"CBMC's log.statistics() / log.status() output.")

    return {
        "name": name,
        "elapsed": elapsed,
        "timed_out": timed_out,
        "timed_out_runs": int(timed_out),
        "sampling_freq": freq,
        "timings": timings,
        "functions": functions[:30],
        "perf_data": str(perf_data),
        "bench_dir": str(bench_dir),
    }


def aggregate_runs(run_list, runs):
    """Combine the results of several runs of one benchmark.

    Timings and the elapsed time are averaged over the runs that finished;
    runs stopped by the timeout would otherwise lower the phase averages
    (their timings lack the phases they did not reach) and raise the elapsed
    average. The profile is that of the last run that finished. If no run
    finished, the result is marked as timed out and has the profile, elapsed
    time and timings of the last run."""
    completed = [r for r in run_list if not r.get("timed_out")]
    base = completed if completed else run_list[-1:]
    last = base[-1]

    timings = {}
    for key in sorted({k for r in base for k in r["timings"]}):
        vals = [r["timings"][key] for r in base if key in r["timings"]]
        timings[key] = statistics.mean(vals)
        if len(vals) > 1:
            timings[f"{key}_stddev"] = statistics.stdev(vals)
    elapsed_vals = [r["elapsed"] for r in base]

    result = {
        "name": last["name"],
        "elapsed": statistics.mean(elapsed_vals),
        "timed_out": not completed,
        "timed_out_runs": len(run_list) - len(completed),
        "sampling_freq": last.get("sampling_freq"),
        "timings": timings,
        "functions": last["functions"],
        "perf_data": last["perf_data"],
        "bench_dir": last["bench_dir"],
        "runs": runs,
    }
    if len(elapsed_vals) > 1:
        result["elapsed_stddev"] = statistics.stdev(elapsed_vals)
    return result


def run_profile_set(cbmc, benchmarks, output_dir, fg_dir, timeout, memory_mb,
                    skip_solver, runs=1):
    """Run all benchmarks with a given CBMC binary, optionally multiple times.

    When runs > 1, returns averaged timings with stddev for statistical
    significance.
    """
    if runs == 1:
        results = []
        all_folded = []
        for bench in benchmarks:
            r = run_benchmark(cbmc, bench, output_dir,
                              timeout, memory_mb, skip_solver)
            if r:
                folded = generate_flamegraph(fg_dir, r)
                if folded:
                    all_folded.append(folded)
                results.append(r)
        return results, all_folded

    # Multi-run mode: run each benchmark `runs` times, average timings
    all_results = {}  # name -> [result, ...]
    for run_idx in range(runs):
        info(f"Run {run_idx + 1}/{runs}")
        run_dir = output_dir / f"run_{run_idx}"
        for bench in benchmarks:
            r = run_benchmark(cbmc, bench, run_dir,
                              timeout, memory_mb, skip_solver)
            if r:
                all_results.setdefault(bench["name"], []).append(r)

    # Average results, keep the last completed run's perf data for flamegraphs
    results = []
    all_folded = []
    for bench in benchmarks:
        run_list = all_results.get(bench["name"], [])
        if not run_list:
            continue
        result = aggregate_runs(run_list, runs)
        folded = generate_flamegraph(fg_dir, result)
        if folded:
            all_folded.append(folded)
        results.append(result)

    return results, all_folded


def generate_flamegraph(fg_dir, result, title_suffix=""):
    """Generate flamegraph SVG from perf data. Returns folded stacks or None."""
    bench_dir = Path(result["bench_dir"])
    perf_data = result["perf_data"]
    svg = bench_dir / "flamegraph.svg"

    stacks, problem = run_perf_script(perf_data, PERF_SCRIPT_TIMEOUT)
    if problem:
        warn(f"[{result['name']}] {problem}")
        return None

    try:
        collapse = subprocess.run(
            [str(fg_dir / "stackcollapse-perf.pl")],
            input=stacks, capture_output=True, text=True, timeout=60)

        if not collapse.stdout.strip():
            warn(f"[{result['name']}] No stack data to generate flamegraph")
            return None

        title = f"CBMC Profile: {result['name']}{title_suffix}"
        fg_result = subprocess.run(
            [str(fg_dir / "flamegraph.pl"), "--title", title],
            input=collapse.stdout, capture_output=True, text=True, timeout=60)
        if fg_result.returncode != 0:
            warn(f"[{result['name']}] flamegraph.pl failed")
            return None

        svg.write_text(fg_result.stdout)
        ok(f"[{result['name']}] Flamegraph: {svg}")
        return collapse.stdout
    except (subprocess.TimeoutExpired, subprocess.CalledProcessError, OSError) as e:
        warn(f"[{result['name']}] Flamegraph generation failed: {e}")
        return None


def generate_aggregated_flamegraph(fg_dir, all_folded, output_dir):
    """Generate a combined flamegraph from all benchmarks."""
    combined = "\n".join(all_folded)
    svg = output_dir / "aggregated.svg"
    try:
        fg_result = subprocess.run(
            [str(fg_dir / "flamegraph.pl"),
             "--title", "CBMC Aggregated Profile (all benchmarks)"],
            input=combined, capture_output=True, text=True, timeout=60)
        svg.write_text(fg_result.stdout)
        ok(f"Aggregated flamegraph: {svg}")
    except (subprocess.TimeoutExpired, OSError) as e:
        warn(f"Aggregated flamegraph failed: {e}")
