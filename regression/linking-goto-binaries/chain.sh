#!/usr/bin/env bash

set -e

goto_cc=$1
cbmc=$2
is_windows=$3

main=${*:$#}
main=${main%.c}
args=${*:4:$#-4}

# the options are the other source files and options for cbmc
sources=()
cbmc_options=()
for arg in ${args}; do
  case "${arg}" in
    *.c) sources+=("${arg}") ;;
    *) cbmc_options+=("${arg}") ;;
  esac
done

# compile the main file and the others, then link them in this order
objects=("${main}.gb")
if [[ "${is_windows}" == "true" ]]; then
  $goto_cc /c "${main}.c" "/Fo${main}.gb"
else
  $goto_cc -c -o "${main}.gb" "${main}.c"
fi
for source in "${sources[@]}"; do
  next=${source%.c}
  if [[ "${is_windows}" == "true" ]]; then
    $goto_cc /c "${next}.c" "/Fo${next}.gb"
  else
    $goto_cc -c -o "${next}.gb" "${next}.c"
  fi
  objects+=("${next}.gb")
done

if [[ "${is_windows}" == "true" ]]; then
  $goto_cc "${objects[@]}" "/Fefinal.gb"
else
  $goto_cc "${objects[@]}" -o "final.gb"
fi

$cbmc --validate-goto-model "final.gb" "${cbmc_options[@]}"
