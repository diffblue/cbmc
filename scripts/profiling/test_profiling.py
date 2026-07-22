"""Unit tests for the profiling package.

Run from the repository root with:
  python3 -m unittest scripts.profiling.test_profiling
"""

import contextlib
import io
import signal
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from . import analysis, runner


def _result(name, functions=(), timed_out=False, elapsed=1.0, timings=None,
            runs=None):
    result = {
        "name": name,
        "elapsed": elapsed,
        "timed_out": timed_out,
        "timed_out_runs": int(timed_out),
        "timings": timings or {},
        "functions": list(functions),
        "perf_data": f"/nonexistent/{name}/perf.data",
        "bench_dir": f"/nonexistent/{name}",
    }
    if runs is not None:
        result["runs"] = runs
    return result


def _function(symbol, samples, module="cbmc"):
    return {"pct": 1.0, "samples": samples, "module": module,
            "symbol": symbol}


class FakeProcess:
    """Stands in for the Popen object of perf record."""

    pid = 4242

    def __init__(self, outcomes):
        # Each outcome is a (stdout, stderr) pair or an exception to raise.
        self.outcomes = list(outcomes)
        self.signals = []

    def communicate(self, timeout=None):
        outcome = self.outcomes.pop(0)
        if isinstance(outcome, Exception):
            raise outcome
        return outcome

    def send_signal(self, sig):
        self.signals.append(sig)


class SamplingFrequencyTest(unittest.TestCase):
    def test_threshold(self):
        threshold = runner.LONG_RUN_TIMEOUT_THRESHOLD
        self.assertEqual(runner.sampling_frequency(threshold),
                         runner.SAMPLING_FREQ)
        self.assertEqual(runner.sampling_frequency(threshold + 1),
                         runner.SAMPLING_FREQ_LONG)

    def test_default_timeout_keeps_the_high_rate(self):
        self.assertEqual(runner.sampling_frequency(runner.DEFAULT_TIMEOUT),
                         runner.SAMPLING_FREQ)


class ParserTest(unittest.TestCase):
    def test_perf_report(self):
        report = (
            "# Overhead  Samples  Command  Shared Object  Symbol\n"
            "    12.50%      125  cbmc     cbmc           [.] irept::find\n"
            "     2.00%       20  cbmc     libc.so.6      [.] malloc\n")
        self.assertEqual(runner.parse_perf_report(report), [
            {"pct": 12.5, "samples": 125, "module": "cbmc",
             "symbol": "irept::find"},
            {"pct": 2.0, "samples": 20, "module": "libc.so.6",
             "symbol": "malloc"}])

    def test_cbmc_timings(self):
        output = ("Runtime Symex: 1.5s\n"
                  "size of program expression: 42 steps\n"
                  "slicing removed 7 assignments\n"
                  "Runtime Convert SSA: 0.25s\n")
        self.assertEqual(runner.parse_cbmc_timings(output), {
            "Symex": 1.5, "program_steps": 42, "sliced_assignments": 7,
            "Convert SSA": 0.25})


class RecordTest(unittest.TestCase):
    def _record(self, process):
        with mock.patch.object(runner.subprocess, "Popen",
                               return_value=process), \
                mock.patch.object(runner.os, "killpg") as killpg:
            output, _, timed_out = runner._record(["perf"], 5, (0, 0))
        return output, timed_out, killpg

    def test_completed(self):
        process = FakeProcess([("out\n", "err\n")])
        output, timed_out, killpg = self._record(process)
        self.assertFalse(timed_out)
        self.assertEqual(output, "out\nerr\n")
        self.assertEqual(process.signals, [])
        killpg.assert_not_called()

    def test_timeout_interrupts_perf_and_keeps_the_output(self):
        process = FakeProcess([
            subprocess.TimeoutExpired("perf", 5),
            ("Runtime Symex: 1.5s\n", "")])
        output, timed_out, killpg = self._record(process)
        self.assertTrue(timed_out)
        self.assertEqual(process.signals, [signal.SIGINT])
        self.assertIn("Runtime Symex", output)
        killpg.assert_not_called()

    def test_timeout_kills_the_process_group_if_perf_hangs(self):
        process = FakeProcess([
            subprocess.TimeoutExpired("perf", 5),
            subprocess.TimeoutExpired("perf", runner.INTERRUPT_GRACE_PERIOD),
            ("", "")])
        _, timed_out, killpg = self._record(process)
        self.assertTrue(timed_out)
        killpg.assert_called_once_with(FakeProcess.pid, signal.SIGKILL)


class PerfReportTest(unittest.TestCase):
    def _report(self, **run):
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(runner.subprocess, "run", **run):
            return runner._perf_report(Path(tmp) / "perf.data", Path(tmp))

    def test_failure_includes_stderr(self):
        failed = subprocess.CompletedProcess(
            [], 255, stdout="", stderr="unknown option `no-inline'\n")
        _, problem = self._report(return_value=failed)
        self.assertIn("exit 255", problem)
        self.assertIn("unknown option", problem)

    def test_timeout(self):
        _, problem = self._report(
            side_effect=subprocess.TimeoutExpired("perf", 1))
        self.assertIn("timed out", problem)

    def test_success(self):
        done = subprocess.CompletedProcess([], 0, stdout="report", stderr="")
        self.assertEqual(self._report(return_value=done), ("report", None))


class AggregateRunsTest(unittest.TestCase):
    def test_timed_out_runs_are_left_out_of_the_averages(self):
        runs = [
            _result("b", [_function("first", 1)], elapsed=10.0,
                    timings={"Symex": 9.0}),
            _result("b", [_function("partial", 1)], elapsed=120.0,
                    timed_out=True),
            _result("b", [_function("last", 1)], elapsed=11.0,
                    timings={"Symex": 10.0}),
        ]
        runs[1]["bench_dir"] = "/nonexistent/timed-out"
        result = runner.aggregate_runs(runs, 3)
        self.assertFalse(result["timed_out"])
        self.assertEqual(result["timed_out_runs"], 1)
        self.assertEqual(result["timings"]["Symex"], 9.5)
        self.assertEqual(result["elapsed"], 10.5)
        self.assertEqual(result["functions"][0]["symbol"], "last")

    def test_profile_of_the_last_completed_run(self):
        runs = [_result("b", [_function("completed", 1)]),
                _result("b", [_function("partial", 1)], timed_out=True)]
        result = runner.aggregate_runs(runs, 2)
        self.assertEqual(result["functions"][0]["symbol"], "completed")

    def test_all_runs_timed_out(self):
        runs = [_result("b", timed_out=True, elapsed=120.0,
                        timings={"Symex": 3.0}) for _ in range(2)]
        result = runner.aggregate_runs(runs, 2)
        self.assertTrue(result["timed_out"])
        self.assertEqual(result["timed_out_runs"], 2)
        self.assertEqual(result["timings"], {"Symex": 3.0})


class RunProfileSetTest(unittest.TestCase):
    def test_multiple_runs(self):
        outcomes = iter([
            _result("b", timings={"Symex": 1.0}),
            _result("b", timed_out=True),
        ])
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(runner, "run_benchmark",
                                  side_effect=lambda *a: next(outcomes)), \
                mock.patch.object(runner, "generate_flamegraph",
                                  return_value=None), \
                contextlib.redirect_stdout(io.StringIO()):
            results, folded = runner.run_profile_set(
                "cbmc", [{"name": "b"}], Path(tmp), Path(tmp), 10, 100,
                True, runs=2)
        self.assertEqual(len(results), 1)
        self.assertEqual(results[0]["timed_out_runs"], 1)
        self.assertEqual(results[0]["timings"]["Symex"], 1.0)
        self.assertEqual(folded, [])


class InterpretResultsTest(unittest.TestCase):
    def test_no_samples(self):
        lines = analysis.interpret_results([_result("a")], [])
        self.assertTrue(lines[0].startswith("Insufficient samples"))

    def test_no_samples_after_timeout(self):
        lines = analysis.interpret_results(
            [_result("a", timed_out=True), _result("b")], [])
        self.assertIn("a (timed out)", lines[0])
        self.assertNotIn("Insufficient", "\n".join(lines))

    def test_timed_out_benchmark_among_complete_ones(self):
        results = [_result("a", [_function("f", 100)]),
                   _result("b", [_function("g", 10)], timed_out=True)]
        lines = analysis.interpret_results(results, [])
        self.assertTrue(lines[0].startswith("WARNING"))
        self.assertIn("b (timed out)", lines[0])

    def test_some_runs_timed_out(self):
        result = _result("a", [_function("f", 100)], runs=3)
        result["timed_out_runs"] = 1
        lines = analysis.interpret_results([result], [])
        self.assertIn("a (1 of 3 runs timed out)", lines[0])


class DiffSummaryTest(unittest.TestCase):
    def test_timed_out_side_is_not_compared(self):
        a = [_result("b", [_function("f", 10)], timings={"Symex": 8.0})]
        b = [_result("b", [_function("f", 1)], timed_out=True)]
        with tempfile.TemporaryDirectory() as tmp, \
                contextlib.redirect_stdout(io.StringIO()):
            analysis.print_diff_summary(a, b, "base", "head", Path(tmp))
            summary = (Path(tmp) / "diff_summary.txt").read_text()
        self.assertIn("(timed out with head, not compared)", summary)
        self.assertNotIn("-100.0%", summary)
        self.assertNotIn(" f ", summary)


if __name__ == "__main__":
    unittest.main()
