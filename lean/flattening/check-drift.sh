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
# name has to be used -- no `class::method` qualification.  Overloaded names
# (add_sub, shift, incrementer, adder_no_overflow, divider) match every
# overload, which is what we want.
F=src/solvers/flattening/bv_utils.cpp
FUNCTIONS="
build_constant:$F
from_constant:$F
is_one:$F
set_equal:$F
extract:$F
extract_msb:$F
extract_lsb:$F
concatenate:$F
select:$F
extension:$F
full_adder:$F
carry:$F
adder:$F
carry_out:$F
add_sub:$F
saturating_add_sub:$F
overflow_add:$F
overflow_sub:$F
adder_no_overflow:$F
shift:$F
negate:$F
negate_no_overflow:$F
overflow_negate:$F
incrementer:$F
inverted:$F
unsigned_multiplier:$F
unsigned_multiplier_no_overflow:$F
signed_multiplier:$F
cond_negate:$F
absolute_value:$F
cond_negate_no_overflow:$F
signed_multiplier_no_overflow:$F
multiplier:$F
multiplier_no_overflow:$F
signed_divider:$F
divider:$F
unsigned_divider:$F
equal:$F
lt_or_le:$F
rel:$F
is_constant:$F
cond_implies_equal:$F
verilog_bv_normal_bits:$F
convert_shift:src/solvers/flattening/boolbv_shift.cpp
"

cd "$(dirname "$0")/../.."

AUDITED_SHA=${2:-$(git log -1 --format=%H -- lean/flattening/AUDIT.md)}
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

# The headers carry the inline functions and the propt interface the model
# mirrors.
for file in src/solvers/flattening/bv_utils.h src/solvers/prop/prop.h; do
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
