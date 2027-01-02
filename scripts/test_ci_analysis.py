"""Unit tests for the pure helper functions in ci_analysis.py.

The bulk of ci_analysis.py is I/O-bound on the ``gh`` CLI and not unit-tested
here, but the parsing of the run list, the aggregation helpers and the two
summary renderers are pure functions over plain strings, dicts and lists and
are worth pinning down.

Run with pytest::

    python3 -m pytest scripts/test_ci_analysis.py

or, without pytest, with just the standard library (this calls every
``test_*`` function of this module)::

    python3 scripts/test_ci_analysis.py
"""

import contextlib
import io
import os
import sys

# Make ``import ci_analysis`` work regardless of the working directory pytest
# is invoked from.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import ci_analysis as ci  # noqa: E402


def test_median_odd():
    assert ci.median([3, 1, 2]) == 2


def test_median_even():
    assert ci.median([1, 2, 3, 4]) == 2.5


def test_median_single():
    assert ci.median([7]) == 7


def test_median_empty_is_zero():
    # The 0.0-for-empty behaviour is relied on by _stats/_critical_paths.
    assert ci.median([]) == 0.0


def test_stats_empty():
    assert ci._stats([]) == "n=0"


def test_stats_reports_count_and_median():
    assert ci._stats([60, 120, 180]) == "2m 00s (med) · 1m 00s–3m 00s · n=3"


def test_parse_run_list():
    raw = ("123\tsuccess\tabcdef0123\t2026-06-12T13:09:23Z\n"
           "\n"
           "   \n"
           "456\n")
    assert ci._parse_run_list(raw) == [
        {"id": 123, "conclusion": "success", "sha": "abcdef0123",
         "created": "2026-06-12T13:09:23Z"},
        # A short line gets the fallbacks for the missing fields.
        {"id": 456, "conclusion": "?", "sha": "", "created": ""},
    ]


def test_parse_run_list_empty():
    assert ci._parse_run_list("") == []


def _job(name, duration_s, status="success"):
    """A job as returned by ``get_job_durations``."""
    return {"name": name, "status": status, "duration_s": duration_s}


def test_slowest_job_per_run_empty():
    assert ci._slowest_job_per_run({"jobs": []}) == ("(none)", 0.0)


def test_slowest_job_per_run_picks_max():
    result = {"jobs": [_job("a", 10), _job("b", 30), _job("c", 20)]}
    assert ci._slowest_job_per_run(result) == ("b", 30)


def test_slowest_job_per_run_ignores_unsuccessful_jobs():
    result = {"jobs": [_job("a", 10), _job("b", 30, "cancelled"),
                       _job("c", 20, "failure")]}
    assert ci._slowest_job_per_run(result) == ("a", 10)


def _run(suites, status="success"):
    """A minimal run dict carrying one job's ctest suite durations."""
    return {"jobs": [_job("job", sum(s["duration_s"] for s in suites),
                          status)],
            "details": {"job": {"ctest_tests": suites}}}


def test_critical_path_name_matches_reported_median():
    # Suite X is slowest in run 1 and suite Y in run 2, but X has the larger
    # median across both runs. The reported suite name must therefore be X and
    # the reported median must be X's median -- i.e. name and figure stay
    # consistent even when the per-run slowest suite differs.
    run1 = _run([{"name": "X", "duration_s": 100},
                 {"name": "Y", "duration_s": 10}])
    run2 = _run([{"name": "X", "duration_s": 90},
                 {"name": "Y", "duration_s": 95}])
    cp = ci._critical_paths([run1, run2])["job"]
    assert cp["longest_suite"] == "X"
    assert cp["longest_med"] == 95            # median(100, 90)
    assert cp["total_med"] == ci.median([110, 185])
    assert cp["n"] == 2


def test_critical_path_total_from_same_runs_as_longest_suite():
    # Suite X only appears in run 1 (say, it was renamed afterwards). The
    # total must come from the same run as X's median; a median over all
    # three runs (30) would be smaller than the longest suite (100).
    run1 = _run([{"name": "X", "duration_s": 100},
                 {"name": "Y", "duration_s": 10}])
    run2 = _run([{"name": "Y", "duration_s": 20}])
    run3 = _run([{"name": "Y", "duration_s": 30}])
    cp = ci._critical_paths([run1, run2, run3])["job"]
    assert cp == {"longest_med": 100, "longest_suite": "X",
                  "total_med": 110, "n": 1}


def test_critical_path_ignores_jobs_without_ctest_suites():
    runs = [{"jobs": [_job("job", 10)],
             "details": {"job": {"ctest_tests": []}}}]
    assert ci._critical_paths(runs) == {}


def test_critical_path_ignores_unsuccessful_jobs():
    # A cancelled job that only reported the short suite must not replace the
    # successful run's total.
    ok = _run([{"name": "X", "duration_s": 100},
               {"name": "Y", "duration_s": 10}])
    cancelled = _run([{"name": "Y", "duration_s": 10}], "cancelled")
    cp = ci._critical_paths([ok, cancelled, cancelled])["job"]
    assert cp == {"longest_med": 100, "longest_suite": "X",
                  "total_med": 110, "n": 1}


def _suite(name, duration_s):
    return {"name": name, "status": "Passed", "duration_s": duration_s}


def _mixed_results():
    """Five runs of two jobs and a skipped one. Job ``macos`` succeeds in two
    runs, and in three runs fails or is cancelled after 15 minutes, when only
    its ``unit`` suite has finished. Job ``linux`` fails early in one run."""
    def run(created, conclusion, macos, linux):
        macos_s, macos_status, macos_suites = macos
        return {
            "conclusion": conclusion, "sha": "abcdef0123",
            "created": created,
            "jobs": [_job("macos", macos_s, macos_status),
                     _job(*linux),
                     _job("docs", 0, "skipped")],
            "details": {"macos": {"ctest_tests": macos_suites,
                                  "make_suites": [],
                                  "individual_tests": {}}},
        }
    complete = [_suite("regression-cbmc", 1500), _suite("unit", 300)]
    partial = [_suite("unit", 300)]
    return [
        run("2026-06-01T10:00:00Z", "success", (3600, "success", complete),
            ("linux", 1200)),
        run("2026-06-02T10:00:00Z", "success", (3600, "success", complete),
            ("linux", 1300)),
        run("2026-06-03T10:00:00Z", "failure", (900, "failure", partial),
            ("linux", 60, "failure")),
        run("2026-06-04T10:00:00Z", "cancelled",
            (900, "cancelled", partial), ("linux", 1250)),
        run("2026-06-05T10:00:00Z", "cancelled",
            (900, "cancelled", partial), ("linux", 1250)),
    ]


def test_aggregate_uses_only_successful_jobs():
    agg = ci._aggregate(_mixed_results())
    assert agg["jobs"] == [("macos", [3600, 3600]),
                           ("linux", [1200, 1300, 1250, 1250])]
    assert agg["unsuccessful"] == [("macos", "cancelled", 2),
                                   ("linux", "failure", 1),
                                   ("macos", "failure", 1)]
    assert agg["ctest_suites"] == [
        ("macos / regression-cbmc", [1500, 1500]),
        ("macos / unit", [300, 300])]
    # The trend keeps every run, most recent first.
    assert [(t["date"], t["conclusion"], t["slowest_job"], t["slowest_s"])
            for t in agg["trend"]] == [
        ("2026-06-05 10:00", "cancelled", "linux", 1250),
        ("2026-06-04 10:00", "cancelled", "linux", 1250),
        ("2026-06-03 10:00", "failure", "(none)", 0.0),
        ("2026-06-02 10:00", "success", "macos", 3600),
        ("2026-06-01 10:00", "success", "macos", 3600),
    ]


def test_aggregate_without_dates_has_no_trend():
    results = _mixed_results()
    for r in results:
        r["created"] = ""
    assert ci._aggregate(results)["trend"] == []


def test_markdown_summary():
    md = ci.generate_markdown_summary(_mixed_results(), top=20,
                                      branch="develop", event="push")
    lines = md.splitlines()
    assert lines[0] == "# CI Performance Analysis (5 runs)"
    assert "branch=develop, event=push, of any conclusion" in md
    for header in [
            "| Date | Commit | Result | Slowest successful job | Duration |",
            "| Job | Median | Min | Max | Runs |",
            "| Job | Conclusion | Runs |",
            "| Job | Longest suite (median) | Suite | Σ suites (median) "
            "| Runs |",
            "| Job / Suite | Median | Min | Max | Runs |"]:
        assert header in lines
    for row in [
            "| 2026-06-05 10:00 | abcdef0123 | cancelled | linux | 20m 50s |",
            "| 2026-06-03 10:00 | abcdef0123 | failure | (none) | 0s |",
            "| 2026-06-01 10:00 | abcdef0123 | success | macos | 1h 00m 00s |",
            # Neither the macOS jobs stopped after 15m nor the Linux job that
            # failed after 1m enter the figures. With them, the median of
            # macos would be 15m.
            "| macos | 1h 00m 00s | 1h 00m 00s | 1h 00m 00s | 2 |",
            "| linux | 20m 50s | 20m 00s | 21m 40s | 4 |",
            "| macos | cancelled | 2 |",
            "| linux | failure | 1 |",
            "| macos | failure | 1 |",
            # With the partial suite lists, the total would be 5m.
            "| macos | 25m 00s | regression-cbmc | 30m 00s | 2 |",
            "| macos / unit | 5m 00s | 5m 00s | 5m 00s | 2 |"]:
        assert row in lines
    # Skipped jobs are neither in the figures nor counted as unsuccessful.
    assert "docs" not in md


def test_markdown_summary_states_actual_filter():
    md = ci.generate_markdown_summary(_mixed_results(), top=20,
                                      branch="", event="pull_request")
    assert "branch=any, event=pull_request, of any conclusion" in md


def test_text_summary():
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        ci.print_cross_run_summary(_mixed_results(), top=20,
                                   branch="develop", event="push")
    text = out.getvalue()
    assert "Runs: branch=develop, event=push, any conclusion." in text
    assert "1h 00m 00s (med) · 1h 00m 00s–1h 00m 00s · n=2  macos" in text
    assert "    2 x cancelled  macos" in text
    assert "    1 x   failure  linux" in text
    assert ("25m 00s  (of 30m 00s total, n=2)  macos: regression-cbmc"
            in text)


if __name__ == "__main__":
    # Without pytest: run every test function of this module in order. A
    # failing assertion raises, which prints a traceback and exits non-zero.
    tests = [(name, func) for name, func in list(globals().items())
             if name.startswith("test_") and callable(func)]
    for name, func in tests:
        func()
        print(f"{name} PASSED")
    print(f"{len(tests)} tests passed")
