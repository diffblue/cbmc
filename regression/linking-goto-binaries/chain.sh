#!/usr/bin/env bash

set -e

goto_cc=$1
cbmc=$2
is_windows=$3

# The test's main source file is the last argument, the other source files
# precede it. Each is compiled to a goto binary of its own, and the goto
# binaries are linked in this order: the main one first, then the others.
main=${*:$#}
main=${main%.c}
others=${*:4:$#-4}

objects=("${main}.gb")
for other in ${others}
do
  objects+=("${other%.c}.gb")
done

if [[ "${is_windows}" == "true" ]]; then
  $goto_cc /c "${main}.c" "/Fo${main}.gb"
  for other in ${others}
  do
    $goto_cc /c "${other}" "/Fo${other%.c}.gb"
  done
  $goto_cc "${objects[@]}" "/Fefinal.gb"
else
  $goto_cc -c -o "${main}.gb" "${main}.c"
  for other in ${others}
  do
    $goto_cc -c -o "${other%.c}.gb" "${other}"
  done
  $goto_cc "${objects[@]}" -o "final.gb"
fi

$cbmc --validate-goto-model "final.gb"
