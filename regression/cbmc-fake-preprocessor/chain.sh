#!/usr/bin/env bash

# Usage: chain.sh <cbmc> [options] <file>
# Runs <cbmc> [options] <file> with the test directory, in which test.pl runs
# the test, first on PATH. The gcc and clang scripts of the test directory
# thus replace the preprocessor that cbmc runs (gcc on Linux, clang on macOS
# and FreeBSD).

set -e

cbmc=$1
name=${*:$#}
options=${*:2:$#-2}

PATH="$PWD:$PATH"
export PATH

# shellcheck disable=SC2086
exec "${cbmc}" ${options} "${name}"
