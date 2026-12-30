# CBMC CI infrastructure

This folder contains implementation and configuration files for
our CI infrastructure on top of Github Actions. Aside from CI,
it also contains packaging and automated release scripts.

The files in this folder correspond to:

* `build-and-test-Xen.yaml` -> Build Xen using CBMC tools.
* `csmith.yaml` -> Run 10 randomly generated CSmith tests per Pull Request.
* `doxygen-check.yaml` -> Build project doxygen documentation per Pull Request.
* `pull-request-check-cpplint.sh` -> Script that's called per Pull Request to execute
  `cpplint` over changes.
* `pull-request-check-clang-format.sh` -> Script that's called per Pull Request
  to execute `clang-format` over changes.
* `pull-request-checks.yaml` -> Configuration file for the Github Actions CI jobs
  for the various platforms.
* `regular-release.yaml` -> Configuration file for performing an automated release
  every time a tag of a specific form (`cbmc-x.y.z`) is pushed.
* `release-packages.yaml` -> Configuration file for performing building of build
  artifacts that are attached to release when it's being made. Invoked when a
  regular release is performed.

## CI Platforms

We are currently building and testing CBMC under the following configurations:

* `make` * `gcc` * `linux` (ubuntu 24.04)
* `make` * `clang` * `linux` (ubuntu 22.04, 24.04)
* `cmake` * `gcc` * `linux` (ubuntu 22.04, 24.04)
* `cmake` * `gcc-14` * `linux` (ubuntu 24.04)
* `cmake` * `gcc` * `linux` (ubuntu 22.04 32-bit)
* `make` * `clang` * `macos` (15, x86-64)
* `cmake` * `clang` * `macos` (26, arm64)
* `cmake` * `vs` * `windows` (vs2025)
* `make` * `vs` * `windows` (vs2022)

Aside from the main platform builds for testing, we are also performing
some auxiliary builds that test packaging support to be up-to-date. We
do that for:

* a `docker` image
* a `ubuntu-24.04` package
* a `windows-msi` installer package

Last but not least, we are also performing a coverage statistics collection
job, which builds CBMC with coverage information on, and then runs the tests,
finally uploading the results to [Codecov](https://about.codecov.io) which
then updates pull request with coverage statistics after the job has finished
running.

## Cancelling superseded runs

Every workflow with a `pull_request` trigger has this block at the top
level:

```yaml
# Cancel the runs of a pull request that a newer push to it supersedes.
# Any other run gets a group of its own, so it never waits and is never
# cancelled.
concurrency:
  group: ${{ github.workflow }}-${{ github.event.pull_request.number || github.run_id }}
  cancel-in-progress: true
```

All runs of one workflow for one pull request share a group, so a new push to
the pull request cancels that workflow's queued or running runs for earlier
pushes. Runs for any other event, such as pushes to `develop`, use their
unique run ID instead, so they neither wait for nor cancel each other, and
every merge gets a full set of results; for example, the run of
`coverage.yaml` for each merge uploads the Codecov baseline that pull requests
are compared with. The group uses the pull request number rather than the
branch name, as pull requests from different forks can have the same branch
name. Copy the block into new workflows that have a `pull_request` trigger. Do
not add it to the workflows without one (`regular-release.yaml`,
`release-packages.yaml` and `ci-analysis.yaml`): they must run for every event
that triggers them, and a release run must never be cancelled.

## Maven downloads

Building the Java models library and the classes of the JBMC regression tests
downloads Maven plugins and their dependencies. Maven Central answers with
HTTP 429 ("Too Many Requests") when an IP address downloads too much, and
GitHub-hosted runners share their addresses with other users' jobs. Every job
that runs Maven therefore uses the `setup-maven` action in
`.github/actions/setup-maven` after installing Maven: it makes Maven download
from Google's mirror of Maven Central, with Maven Central as fallback, and
caches the local Maven repository. Add it to new jobs that build JBMC.
