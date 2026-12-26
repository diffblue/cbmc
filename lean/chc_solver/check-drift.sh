#!/bin/sh
# Has any audited function changed since the audit?
#
# The Lean development in this directory models the C++ functions listed
# below, with line citations in AUDIT.md.  A line citation is wrong the moment
# someone edits the file, so this script reports the audited functions whose
# definition has changed since the audit was last brought up to date -- which
# is the commit that last changed AUDIT.md.  A change that updates the audit
# in the same commit therefore reports nothing, and a change that does not
# reports the functions a reviewer has to look at.  Non-empty output means
# AUDIT.md needs re-reading; it does not mean a theorem is wrong.
#
# Usage: ./check-drift.sh [ref [audited-sha]]
#        default ref: HEAD; default audited-sha: last commit touching AUDIT.md

set -e

REF=${1:-HEAD}

# `git log -L :name:file` splits its argument on ':', so the bare function
# name has to be used -- no `class::method` qualification.
FUNCTIONS="
solver:src/cprover/solver.cpp
is_subsumed:src/cprover/inductiveness.cpp
count_frame:src/cprover/inductiveness.cpp
inductiveness_check:src/cprover/inductiveness.cpp
propagate:src/cprover/propagate.cpp
counterexample_found:src/cprover/counterexample_found.cpp
counterexample:src/cprover/counterexample_found.cpp
generalization:src/cprover/generalization.cpp
add_auxiliary:src/cprover/solver_types.cpp
add_invariant:src/cprover/solver_types.cpp
add_obligation:src/cprover/solver_types.cpp
setup_frames:src/cprover/solver_types.cpp
find_implications:src/cprover/solver_types.cpp
find_properties:src/cprover/solver_types.cpp
overall_outcome:src/cprover/report_properties.cpp
"

cd "$(dirname "$0")/../.."

AUDITED_SHA=${2:-$(git log -1 --format=%H -- lean/chc_solver/AUDIT.md)}
if test -z "$AUDITED_SHA"; then
  echo "AUDIT.md has no commit yet; pass the audited commit explicitly."
  exit 1
fi

drifted=0
for entry in $FUNCTIONS; do
  name=${entry%%:*}
  file=${entry#*:}
  if ! test -f "$file"; then
    echo "GONE     $file (was modelled: $name)"
    drifted=1
    continue
  fi
  changes=$(git log --oneline -L ":$name:$file" "$AUDITED_SHA..$REF" 2>/dev/null \
            | grep -E '^[0-9a-f]{7,} ' || true)
  if test -n "$changes"; then
    echo "DRIFTED  $name ($file)"
    echo "$changes" | sed 's/^/           /'
    drifted=1
  fi
done

# The headers carry the data structures the model mirrors.
for file in src/cprover/solver_types.h src/cprover/solver.h; do
  changes=$(git log --oneline "$AUDITED_SHA..$REF" -- "$file" || true)
  if test -n "$changes"; then
    echo "DRIFTED  $file"
    echo "$changes" | sed 's/^/           /'
    drifted=1
  fi
done

if test "$drifted" = 0; then
  echo "No audited function has changed since $(git log -1 --format='%h (%s)' \
    "$AUDITED_SHA")."
fi
exit $drifted
