"""Utility functions for the profiling tool."""

import shutil
import subprocess
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent

RED = '\033[0;31m'
GREEN = '\033[0;32m'
YELLOW = '\033[0;33m'
BLUE = '\033[0;34m'
NC = '\033[0m'


def die(msg):
    print(f"{RED}[ERROR]{NC} {msg}", file=sys.stderr)
    sys.exit(1)


def info(msg):
    print(f"{BLUE}[INFO]{NC} {msg}")


def ok(msg):
    print(f"{GREEN}[OK]{NC} {msg}")


def warn(msg):
    print(f"{YELLOW}[WARN]{NC} {msg}")


def check_prerequisites():
    """Verify all required tools are installed."""
    info("Checking prerequisites...")

    if not shutil.which("perf"):
        die("perf not found. Install linux-tools-$(uname -r)")

    try:
        paranoid = int(Path("/proc/sys/kernel/perf_event_paranoid").read_text().strip())
    except (FileNotFoundError, ValueError):
        die("Cannot read /proc/sys/kernel/perf_event_paranoid")
    if paranoid > -1:
        die(f"perf_event_paranoid={paranoid} (need -1). "
            "Fix with: sudo sysctl kernel.perf_event_paranoid=-1")

    if not shutil.which("cmake"):
        die("cmake not found")

    ok(f"perf available, perf_event_paranoid={paranoid}")


def ensure_cbmc(build_dir):
    """Check that CBMC binary exists."""
    cbmc = build_dir / "bin" / "cbmc"
    if not cbmc.is_file():
        die(f"CBMC binary not found at {cbmc}. Build first with: "
            f"cmake --build {build_dir} --target cbmc")
    ok(f"CBMC binary: {cbmc}")
    return cbmc


def ensure_flamegraph(flamegraph_dir):
    """Ensure FlameGraph scripts are available."""
    if flamegraph_dir and (Path(flamegraph_dir) / "flamegraph.pl").is_file():
        return Path(flamegraph_dir)

    fg_dir = REPO_ROOT / ".flamegraph"
    if not (fg_dir / "flamegraph.pl").is_file():
        info("Cloning FlameGraph repository...")
        subprocess.run(
            ["git", "clone", "--depth", "1",
             "https://github.com/brendangregg/FlameGraph.git", str(fg_dir)],
            capture_output=True, check=True)
        # Pin to a known good commit for reproducibility
        subprocess.run(
            ["git", "checkout", "v1.0"],
            cwd=str(fg_dir), capture_output=True)
    ok(f"FlameGraph tools: {fg_dir}")
    return fg_dir


def output_tail(text, lines=3):
    """The last few non-empty lines of a tool's output, on one line."""
    tail = [line.strip() for line in text.splitlines() if line.strip()]
    return " | ".join(tail[-lines:]) if tail else "(no output)"


def run_perf_script(perf_data, timeout):
    """Run perf script on perf_data.

    Returns (output, problem), where problem describes a failure (or is
    None).

    --no-inline: resolving inlined frames makes perf spawn addr2line
    processes that have been observed to hang indefinitely on stale ~/.debug
    build-id cache entries. Without it, functions that the compiler inlined
    (for example irept accessors in a Release build) are merged into their
    callers in flamegraphs, as they are in the flat perf report, which is
    what analyze_call_chains matches folded stacks against."""
    try:
        script = subprocess.run(
            ["perf", "script", "--no-inline", "-i", str(perf_data)],
            capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, f"perf script timed out after {timeout}s"
    if script.returncode != 0:
        return None, (f"perf script failed (exit {script.returncode}): "
                      f"{output_tail(script.stderr)}")
    return script.stdout, None
