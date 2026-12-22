#!/usr/bin/env bash
# test.pl driver for the F.16 pass-by-value checker regression corpus.
#
# Usage (via test.pl): chain.sh <checker> [--fix] <fixture.cpp>
#
# The fixtures only include pass_by_value_stub.h, which declares stand-ins for
# `dstringt` and `irep_idt`, so the checker is run with `-- -std=c++17` rather
# than a compile_commands.json. Without `--fix`, the checker's findings are
# printed; with `--fix`, the rewritten fixture (a copy) is printed, so that
# the expected text can be matched. Either way, the exit status is that of
# the checker.
#
# The checker must already be built; scripts/run_pass_by_value_check.sh builds
# it, and the CI job runs that before this corpus.

set -e

checker="$1"
shift

if [ ! -x "$checker" ]; then
  echo "Error: checker '$checker' not built." >&2
  echo "Run scripts/run_pass_by_value_check.sh first to build it." >&2
  exit 1
fi

include_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

# The fixture is the last argument; anything before it is options.
fixture="${@: -1}"
set -- "${@:1:$#-1}"

if [ "${1:-}" = "--fix" ]; then
  work="$(mktemp --suffix=.cpp)"
  trap 'rm -f "$work"' EXIT
  cp "$fixture" "$work"
  "$checker" --fix "$work" -- -std=c++17 -I"$include_dir" >/dev/null
  cat "$work"
else
  "$checker" "$fixture" -- -std=c++17 -I"$include_dir"
fi
