#!/usr/bin/env bash

set -e

goto_cc=$1
goto_instrument=$2
cbmc=$3
is_windows=$4

shift 4

function usage() {
  echo "Usage: chain k [cbmc-options...] test_file.c"
  exit 1
}

# The first argument is k, the last one is the source file, and any arguments
# in between are passed to cbmc.
k=$1
shift
src="${@: -1}"
cbmc_options=("${@:1:$#-1}")
name=`echo $src | cut -d. -f1`

if [[ "${is_windows}" == "true" ]]; then
  $goto_cc "${name}.c" "/Fe${name}.gb"
else
  $goto_cc -o "${name}.gb" "${name}.c"
fi


"$goto_instrument" --k-induction $k --base-case "$name.gb" "$name.base.gb"
if "$cbmc" "${cbmc_options[@]}" "$name.base.gb" ; then
  echo "## Base case passes"
else
  echo "## Base case fails"
fi

"$goto_instrument" --k-induction $k --step-case "$name.gb" "$name.step.gb"
if "$cbmc" "${cbmc_options[@]}" "$name.step.gb" ; then
  echo "## Step case passes"
else
  echo "## Step case fails"
fi
