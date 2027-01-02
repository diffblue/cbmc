"""Benchmark runner and flamegraph generation."""

import os
import re
import resource
import shutil
import signal
import subprocess
import threading
import time
from pathlib import Path

from .utils import die, info, ok, warn

# DWARF stack dump size: 16384 bytes captures ~91% of full call stacks
# while producing 73% smaller perf.data files than the default 65528.
# Empirically validated: max stack depth 57 vs 54 at full size.
DWARF_STACK_SIZE = 16384

# Default perf settings; see perf_settings().
DEFAULT_FREQUENCY = 997
DEFAULT_POST_TIMEOUT = 120

_perf_event_cache = None


def perf_settings(call_graph="dwarf", frequency=DEFAULT_FREQUENCY,
                  post_timeout=DEFAULT_POST_TIMEOUT, inline=True):
    """Settings for recording and post-processing perf data.

    call_graph: "dwarf" (default; copies DWARF_STACK_SIZE bytes of stack per
      sample, works with any build), "fp" (frame pointers: much smaller
      perf.data and lower overhead, suitable for runs of many minutes, but
      needs a build with -fno-omit-frame-pointer) or "lbr" (hardware branch
      records, where supported).
    frequency: sampling frequency in Hz.
    post_timeout: time limit in seconds of each perf report / perf script
      post-processing step.
    inline: whether perf report and perf script show inlined frames, which
      they resolve from the debug info (slow on large recordings)."""
    return {
        "call_graph": call_graph,
        "frequency": frequency,
        "post_timeout": post_timeout,
        "inline": inline,
    }


def _call_graph_option(call_graph):
    if call_graph == "dwarf":
        return f"dwarf,{DWARF_STACK_SIZE}"
    return call_graph


def profiled_module(command, cwd=None):
    """The file name of the executable that `command` runs (in directory
    `cwd`), as perf reports it in the "Shared Object" column: symbolic links
    (goto-gcc, goto-ld) are resolved to the binary they name (goto-cc)."""
    exe = command[0]
    if os.sep not in exe:
        exe = shutil.which(exe) or exe
    elif cwd is not None:
        exe = os.path.join(cwd, exe)
    return Path(os.path.realpath(exe)).name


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
    Both give equivalent function-level profiling results at 997 Hz."""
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


def _run_with_rusage(cmd, cwd, timeout, limits, output_file):
    """Run `cmd` with the address-space limits `limits`, writing its standard
    output and standard error to `output_file`.

    If `cmd` runs longer than `timeout` seconds, it is sent SIGINT, which
    makes perf record stop the profiled command and write out the samples
    collected so far, and SIGKILL if it has not exited 30 seconds later.

    Returns (exit code or None on timeout, elapsed seconds, resource usage).
    The resource usage is that of `cmd` and all its descendants (wait4), so
    for a perf record command it covers perf and the profiled command:
    "user" and "sys" are their CPU seconds, "max_rss_kb" is the largest
    resident set of any one of them in KiB."""
    timed_out = threading.Event()

    def stop(proc, sig):
        timed_out.set()
        try:
            proc.send_signal(sig)
        except ProcessLookupError:
            pass

    start = time.monotonic()
    with open(output_file, "w") as out:
        proc = subprocess.Popen(
            cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=out,
            stderr=subprocess.STDOUT,
            preexec_fn=lambda: resource.setrlimit(
                resource.RLIMIT_AS, limits))
        timers = [threading.Timer(timeout, stop, (proc, signal.SIGINT)),
                  threading.Timer(timeout + 30, stop, (proc, signal.SIGKILL))]
        for t in timers:
            t.start()
        try:
            _, status, ru = os.wait4(proc.pid, 0)
        finally:
            for t in timers:
                t.cancel()
    elapsed = time.monotonic() - start
    proc.returncode = os.waitstatus_to_exitcode(status)
    usage = {
        "wall": elapsed,
        "user": ru.ru_utime,
        "sys": ru.ru_stime,
        "max_rss_kb": ru.ru_maxrss,
        "exit_code": proc.returncode,
    }
    return (None if timed_out.is_set() else proc.returncode), elapsed, usage


def run_benchmark(cbmc, bench, output_dir, timeout, memory_mb, skip_solver,
                  perf=None):
    """Run perf on a single benchmark. Returns parsed results dict.

    A benchmark either names an input "file", which CBMC is run on with the
    benchmark's "args", or gives a complete "command" (any of CBMC's tools,
    for example a goto-cc or goto-ld call to replay), optionally with a
    working directory "cwd"."""
    if perf is None:
        perf = perf_settings()
    name = bench["name"]
    bench_dir = output_dir / name
    bench_dir.mkdir(parents=True, exist_ok=True)

    if "command" in bench:
        cmd = list(bench["command"])
        module = profiled_module(cmd, bench.get("cwd"))
    else:
        # Pre-compile C/C++ sources to goto binaries for more stable
        # measurements
        input_file = bench["file"]
        if Path(input_file).suffix in (".c", ".cpp", ".cc", ".h"):
            gb = compile_to_goto_binary(cbmc, input_file, bench_dir)
            if gb:
                input_file = str(gb)

        cmd = [str(cbmc), input_file] + bench.get("args", [])
        if skip_solver:
            if not any(a in cmd for a in ("--dimacs", "--smt2", "--show-vcc")):
                cmd += ["--dimacs", "--outfile", "/dev/null"]
        # --verbosity 8 == M_STATISTICS (see src/util/message.h); captures
        # the `Runtime ...` lines parsed below without enabling M_DEBUG=10,
        # which dumps every SSA step via SSA_stept::output and distorts the
        # profile.
        cmd += ["--verbosity", "8"]
        module = profiled_module(cmd)

    perf_data = bench_dir / "perf.data"
    cbmc_output = bench_dir / "cbmc_output.txt"

    info(f"[{name}] Recording: {' '.join(cmd)}")

    # Try hardware cycles counter first (more precise); fall back to
    # cpu-clock software event if hardware PMU is unavailable (e.g., in
    # CI containers/VMs).
    perf_event = _detect_perf_event()

    perf_cmd = [
        "perf", "record", "-g",
        "--call-graph", _call_graph_option(perf["call_graph"]),
        "-F", str(perf["frequency"]),
        "-e", perf_event,
        "-o", str(perf_data.resolve()), "--"] + cmd

    # Compute the limits here rather than in preexec_fn: any output there
    # would end up in the captured output, and exceptions abort the child.
    limits = _address_space_limits(memory_mb)

    returncode, elapsed, resources = _run_with_rusage(
        perf_cmd, bench.get("cwd"), timeout, limits, cbmc_output)
    if returncode is None:
        warn(f"[{name}] Timed out after {timeout}s — partial profile collected")
    elif returncode != 0:
        warn(f"[{name}] Exit code {returncode}, see {cbmc_output}")
    cbmc_stdout = cbmc_output.read_text(errors="replace")

    if not perf_data.is_file():
        warn(f"[{name}] No perf data collected")
        return None

    ok(f"[{name}] perf data: {perf_data} "
       f"({perf_data.stat().st_size // 1024}K, {elapsed:.1f}s)")

    # Parse perf report
    report_txt = bench_dir / "perf-report.txt"
    report_cmd = ["perf", "report", "-i", str(perf_data), "--stdio",
                  "--no-children", "--percent-limit", "0.5", "-n"]
    if not perf["inline"]:
        report_cmd.append("--no-inline")
    try:
        report = subprocess.run(
            report_cmd, capture_output=True, text=True, errors="replace",
            timeout=perf["post_timeout"])
        report_stdout = report.stdout
    except subprocess.TimeoutExpired:
        warn(f"[{name}] perf report timed out after "
             f"{perf['post_timeout']}s")
        report_stdout = ""
    report_txt.write_text(report_stdout)

    functions = []
    for line in report_stdout.splitlines():
        m = re.match(r'\s+([\d.]+)%\s+(\d+)\s+\S+\s+(\S+)\s+\[.\]\s+(.*)', line)
        if m:
            functions.append({
                "pct": float(m.group(1)),
                "samples": int(m.group(2)),
                "module": m.group(3),
                "symbol": m.group(4),
            })

    # Parse CBMC timing from verbose output
    timings = {}
    for line in cbmc_stdout.splitlines():
        m = re.match(r'Runtime (\w[\w\s-]*\w): ([\d.e+-]+)s', line)
        if m:
            timings[m.group(1)] = float(m.group(2))
        m = re.match(r'size of program expression: (\d+) steps', line)
        if m:
            timings["program_steps"] = int(m.group(1))
        m = re.match(r'(?:simple )?slicing removed (\d+) assignments', line)
        if m:
            timings["sliced_assignments"] = int(m.group(1))

    # The regexes above are coupled to what CBMC currently emits via
    # log.statistics() / log.status(). If a future change reroutes a
    # timing line to log.progress() or log.debug(), or renames a prefix,
    # they would silently drop everything. Surface that loudly when we
    # have CBMC output (i.e., the run was not a timeout) but parsed
    # nothing, so a maintainer notices and updates the parser. Commands
    # other than CBMC runs print no such lines.
    if cbmc_stdout and not timings and "command" not in bench:
        warn(f"[{name}] No timing lines parsed from CBMC output; "
             f"the regexes in run_benchmark may have drifted from "
             f"CBMC's log.statistics() / log.status() output.")

    return {
        "name": name,
        "module": module,
        "command": cmd,
        "cwd": bench.get("cwd"),
        "command_mode": "command" in bench,
        "elapsed": elapsed,
        "resources": resources,
        "timings": timings,
        "functions": functions[:30],
        "perf_data": str(perf_data),
        "bench_dir": str(bench_dir),
        "inline": perf["inline"],
        "post_timeout": perf["post_timeout"],
    }


def run_profile_set(cbmc, benchmarks, output_dir, fg_dir, timeout, memory_mb,
                    skip_solver, runs=1, perf=None):
    """Run all benchmarks with a given CBMC binary, optionally multiple times.

    When runs > 1, returns averaged timings with stddev for statistical
    significance. `perf` holds the perf_settings() to use.
    """
    if runs == 1:
        results = []
        all_folded = []
        for bench in benchmarks:
            r = run_benchmark(cbmc, bench, output_dir,
                              timeout, memory_mb, skip_solver, perf)
            if r:
                folded = generate_flamegraph(fg_dir, r)
                if folded:
                    all_folded.append(folded)
                results.append(r)
        return results, all_folded

    # Multi-run mode: run each benchmark `runs` times, average timings
    import statistics
    all_results = {}  # name -> [result, ...]
    for run_idx in range(runs):
        info(f"Run {run_idx + 1}/{runs}")
        run_dir = output_dir / f"run_{run_idx}"
        for bench in benchmarks:
            r = run_benchmark(cbmc, bench, run_dir,
                              timeout, memory_mb, skip_solver, perf)
            if r:
                all_results.setdefault(bench["name"], []).append(r)

    # Average results, keep last run's perf data for flamegraphs
    results = []
    all_folded = []
    for bench in benchmarks:
        run_list = all_results.get(bench["name"], [])
        if not run_list:
            continue
        last = run_list[-1]
        # Compute mean and stddev for timings (union of all keys)
        all_timing_keys = set()
        for r in run_list:
            all_timing_keys.update(r["timings"].keys())
        avg_timings = {}
        for key in all_timing_keys:
            vals = [r["timings"].get(key, 0) for r in run_list]
            avg_timings[key] = statistics.mean(vals)
            if len(vals) > 1:
                avg_timings[f"{key}_stddev"] = statistics.stdev(vals)
        elapsed_vals = [r["elapsed"] for r in run_list]
        avg_elapsed = statistics.mean(elapsed_vals)

        avg_resources = {
            key: statistics.mean(r["resources"][key] for r in run_list)
            for key in ("wall", "user", "sys", "max_rss_kb")
        }
        avg_resources["exit_code"] = last["resources"]["exit_code"]

        result = {
            "name": last["name"],
            "module": last["module"],
            "command": last["command"],
            "cwd": last["cwd"],
            "command_mode": last["command_mode"],
            "elapsed": avg_elapsed,
            "resources": avg_resources,
            "timings": avg_timings,
            "functions": last["functions"],
            "perf_data": last["perf_data"],
            "bench_dir": last["bench_dir"],
            "inline": last["inline"],
            "post_timeout": last["post_timeout"],
            "runs": runs,
        }
        if len(elapsed_vals) > 1:
            result["elapsed_stddev"] = statistics.stdev(elapsed_vals)

        folded = generate_flamegraph(fg_dir, result)
        if folded:
            all_folded.append(folded)
        results.append(result)

    return results, all_folded


def generate_flamegraph(fg_dir, result, title_suffix=""):
    """Generate flamegraph SVG from perf data. Returns folded stacks or None.

    The output of perf script, which is large for long recordings, is piped
    into stackcollapse-perf.pl; the folded stacks are kept in
    stacks.folded next to the SVG."""
    bench_dir = Path(result["bench_dir"])
    perf_data = result["perf_data"]
    svg = bench_dir / "flamegraph.svg"
    folded_file = bench_dir / "stacks.folded"
    post_timeout = result.get("post_timeout", DEFAULT_POST_TIMEOUT)

    script_cmd = ["perf", "script", "-i", perf_data]
    if not result.get("inline", True):
        script_cmd.append("--no-inline")

    try:
        with open(folded_file, "w") as folded_out:
            script = subprocess.Popen(
                script_cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            collapse = subprocess.Popen(
                [str(fg_dir / "stackcollapse-perf.pl")],
                stdin=script.stdout, stdout=folded_out)
            # only stackcollapse-perf.pl reads the pipe now
            script.stdout.close()
            try:
                collapse.wait(timeout=post_timeout)
                script.wait(timeout=post_timeout)
            except subprocess.TimeoutExpired:
                script.kill()
                collapse.kill()
                script.wait()
                collapse.wait()
                raise
        if script.returncode != 0:
            warn(f"[{result['name']}] perf script failed (exit {script.returncode})")
            return None

        folded = folded_file.read_text(errors="replace")
        if not folded.strip():
            warn(f"[{result['name']}] No stack data to generate flamegraph")
            return None

        title = f"CBMC Profile: {result['name']}{title_suffix}"
        with open(folded_file) as folded_in:
            fg_result = subprocess.run(
                [str(fg_dir / "flamegraph.pl"), "--title", title],
                stdin=folded_in, capture_output=True, text=True,
                timeout=post_timeout)
        if fg_result.returncode != 0:
            warn(f"[{result['name']}] flamegraph.pl failed")
            return None

        svg.write_text(fg_result.stdout)
        ok(f"[{result['name']}] Flamegraph: {svg}")
        return folded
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
