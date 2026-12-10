#!/usr/bin/env bash

# Usage: chain.sh <goto-cc> <cbmc> <goto-instrument> [options] <script>
# Runs <script> in a new directory "work" inside the test directory, with
# goto-gcc, goto-ld and goto-as (goto-cc invoked under these names), goto-cc,
# cbmc and goto-instrument first on PATH, and passes [options] to it. The
# native gcc, ld, as and ar remain available under their usual names.

set -e

# The script runs in another directory, so make relative tool paths absolute.
absolute()
{
  case "$1" in
    /*) echo "$1" ;;
    *) echo "$PWD/$1" ;;
  esac
}

goto_cc=$(absolute "$1")
cbmc=$(absolute "$2")
goto_instrument=$(absolute "$3")

script=$(absolute "${*:$#}")
options=${*:4:$#-4}

rm -rf work
mkdir -p work/bin
for personality in goto-cc goto-gcc goto-ld goto-as; do
  ln -s "$goto_cc" "work/bin/$personality"
done
ln -s "$cbmc" work/bin/cbmc
ln -s "$goto_instrument" work/bin/goto-instrument
PATH="$PWD/work/bin:$PATH"
export PATH

cd work
# shellcheck disable=SC2086
exec bash "${script}" ${options}
