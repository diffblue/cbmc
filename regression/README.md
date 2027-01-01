# CProver Regression Tests

This folder contains the CProver regression test-suite.

## Tags

### Backend

- `smt-backend`:
  These tests _require_ the SMT backend and do not work with the SAT backend.
  For example, quantified predicates are not fully supported in SAT.
- `broken-smt-backend`:
  These tests are blocked on missing / buggy goto -> SMT translation rules,
  and therefore do not work with any SMT solver.
- `thorough-smt-backend`:
  These tests are too slow to be run in CI with the SMT backend.

### Standard library headers (`cbmc-cpp`)

- `libcxx`:
  These tests need the libc++ headers (`--stdlib libc++`); they are run only
  where libc++ is installed.
- `libstdcxx`:
  These tests pass only with the libstdc++ headers: they check details of
  those headers (internal names, or the header shapes the test was reduced
  from), or with libc++ or the MSVC STL they fail for a known bug, named in
  the desc (with its KNOWNBUG where it could be reduced).
  `regression/cbmc-cpp`'s CMake and Makefile exclude them, and the
  `libstdcxxNN` tags, when cbmc does not preprocess with GNU gcc: with
  MSVC, or where `gcc` is clang (macOS).
- `libstdcxx12`, `libstdcxx13`, `libstdcxx14`, `libstdcxx16`:
  These tests need the libstdc++ headers of GCC 12, 13, 14 or 16
  (respectively) or later.
  cbmc preprocesses with the host `gcc`, so `regression/cbmc-cpp`'s CMake and
  Makefile exclude the tags whose version the host `gcc -dumpversion` does not
  meet (`-X libstdcxx16`): with older headers the test would not exercise the
  header shape it was written for.  A test for such a shape belongs here as
  `CORE gcc-only libstdcxx16`, not as KNOWNBUG.
- `broken-libstdcxx16`:
  A CORE test known to fail with the libstdc++ 16 headers; excluded (like
  `libstdcxx16`, by the host `gcc -dumpversion`) when the host gcc is 16 or
  later.  This is temporary: each such test has a KNOWNBUG, reduced to its
  root cause and named in the test's desc, and the tag is removed when that
  KNOWNBUG is fixed.
- `gcc16`:
  Tests motivated by the libstdc++ 16 header shapes; a grouping tag only (the
  test may pass with older headers too).  Combine with `libstdcxx16` when the
  newer headers are required.
- `cbmc-sources`:
  Tests that type-check CBMC's own sources or headers (`cbmc_sources/`): what
  they test changes whenever those sources, or the headers they include,
  change.  Neither `regression/cbmc-cpp`'s CMake nor its Makefile excludes
  them; use `-X cbmc-sources` to skip them or `-I cbmc-sources` to run only
  them.
- `gnu-extensions`:
  Tests of GNU extensions (`__attribute__`, `__alignof__`, GNU builtins,
  `__complex__`) that both gcc and clang accept; excluded with MSVC.
- `itanium-abi`:
  Tests of class layouts that the Itanium C++ ABI (gcc and clang) defines and
  the MSVC ABI defines differently, such as bit-field allocation; excluded
  with MSVC.
- `gcc-only`:
  Tests that need `goto-cc` in gcc mode (excluded with MSVC or a non-GNU
  build compiler).
- `msvc-stl`:
  Tests of the MSVC STL, which need cl's preprocessing; run only with MSVC.

### Solver

- `broken-cprover-smt-backend`:
  These tests are known to not work with CPROVER SMT2.
- `thorough-cprover-smt-backend`:
  These tests are too slow to be run in CI with CPROVER SMT2.
- `broken-z3-smt-backend`:
  These tests are known to not work with Z3 (the version running on our CI).
- `thorough-z3-smt-backend`:
  These tests are too slow to be run in CI with Z3.

## C++ standard of tests named `cppNN_`

In `cbmc-cpp` and `cpp`, a test whose name (the stem of its desc, or the
directory of a `test.desc`) starts with `cppNN_`, such as `cpp11_` or
`cpp20_`, is about a rule or feature of C++NN.  Its desc selects a C++
standard explicitly: `--cppNN` for cbmc, `-std=c++NN` or `-std=gnu++NN` for
goto-cc (`regression/cpp`).  Without that option the test runs with a default
that depends on the host and on the options: cbmc uses C++98, but C++14 when
it is built for Windows or runs with `--winx64`, `--win32`, `--i386-win32` or
`--os windows` without `--gcc`; goto-cc uses the default of the host compiler.
The desc normally selects the prefix's standard, or a newer one where the test
program or the library headers it includes need it.  A further desc that runs
the same source with another standard adds `-cppMM` to the stem, for example
`cpp20_parenthesized_aggregate_init_one_element-cpp17.desc`.
