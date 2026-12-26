#!/usr/bin/env bash

set -e

symtab2gb_exe=$1
goto_instrument_exe=$2

name=${*:$#}

args=${*:3:$#-3}

$symtab2gb_exe "${name}"

if [[ "${args}" == "--dump-c" ]]; then
  # Print the dumped C code and check that a C compiler, if there is one,
  # accepts it: goto-cc accepts some invalid programs, such as a local variable
  # redeclaring a parameter.
  dump="${name%.*}-dump-c.out"
  rm -f "${dump}"
  $goto_instrument_exe --dump-c a.out "${dump}"
  cat "${dump}"
  for cc in cc gcc clang; do
    if command -v "${cc}" > /dev/null; then
      "${cc}" -fsyntax-only -w -x c "${dump}"
      break
    fi
  done
else
  $goto_instrument_exe "${args}" a.out
fi
