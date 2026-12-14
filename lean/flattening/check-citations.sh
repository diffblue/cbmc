#!/bin/sh
# Print every `<file>.cpp:<line>` citation in this directory together with the
# line it points at, so that the audit can be checked by eye after the C++ has
# moved.  A citation names a file by its base name; it is looked up in
# src/solvers/flattening first and then anywhere under src/.
#
# Usage: ./check-citations.sh [grep-pattern]

set -e

cd "$(dirname "$0")/../.."

grep -rno -E '[a-z_]+\.(cpp|h):[0-9]+(-[0-9]+)?' \
     lean/flattening/AUDIT.md lean/flattening/README.md \
     lean/flattening/Flattening |
  while IFS=: read -r where line citation; do
    file=$(echo "$citation" | cut -d: -f1)
    target=$(echo "$citation" | cut -d: -f2 | cut -d- -f1)
    path=src/solvers/flattening/$file
    if ! test -f "$path"; then
      path=$(find src -name "$file" -print -quit)
    fi
    if test -n "$path" && test -f "$path"; then
      text=$(sed -n "${target}p" "$path" | cut -c1-70)
      printf '%-70s %s\n' "$where:$line -> $citation" "$text"
    else
      printf '%-70s %s\n' "$where:$line -> $citation" "(no such file)"
    fi
  done | { if test -n "$1"; then grep -- "$1"; else cat; fi; }
