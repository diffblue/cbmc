#!/usr/bin/env bash
# scripts/dogfood_goto_cc.sh
#
# Dog-fooding harness: compile CBMC's own source files with goto-cc,
# produce a summary of OK / OK_NOISY (errors leak but .gb produced) /
# FAIL / TIMEOUT / CRASH.
#
# Usage:
#   scripts/dogfood_goto_cc.sh [--baseline|--expand|--all]
#     --baseline  only run files from DOGFOOD_BASELINE below; PASS
#                 if every file in the baseline is OK_CLEAN.  (Used
#                 as the CI regression target.)
#     --expand    run ALL .cpp files under the DOGFOOD_DIRS directories
#                 (produces a bigger summary but never exits non-zero).
#                 Used to find new bugs during development.  Override
#                 the directory list with DOGFOOD_DIRS="src/a src/b", or
#                 give an explicit newline-separated list of files in the
#                 file named by DOGFOOD_FILES (paths relative to the repo;
#                 takes precedence over DOGFOOD_DIRS) -- used to re-run
#                 exactly the set of an earlier sweep for a comparison.
#     --all       run every translation unit of CBMC in COMPILE_COMMANDS
#                 (src, jbmc, unit, regression drivers, and the sources the
#                 build generates, such as the parsers), each with the -I,
#                 -D and -std flags of its own compile command.  Sources of
#                 third-party dependencies that the build fetches (paths
#                 matching the extended regular expression DOGFOOD_EXCLUDE,
#                 default `-src/`, e.g. minisat2-src) are left out.  Never
#                 exits non-zero.  DOGFOOD_FILES restricts the set further.
#                 For all of CBMC including JBMC, configure the build with
#                 -DWITH_JBMC=ON.
#   default behaviour is like --expand but limited to the N smallest
#   files (N=DOGFOOD_SAMPLE_N, default 30).
#
# The modes other than --all take the include path of
# src/util/irep_hash.cpp from COMPILE_COMMANDS and compile with
# -std=c++17.
#
# Environment:
#   GOTO_CC           goto-cc binary (default build/bin/goto-cc)
#   COMPILE_COMMANDS  compile_commands.json (default
#                     build/compile_commands.json)
#   TIMEOUT           seconds per file (default 60); a file that takes
#                     longer is reported as TIMEOUT
#   JOBS              number of files compiled in parallel (default 1)
#   DOGFOOD_MEMLIMIT  address-space limit per goto-cc process in KiB
#                     (ulimit -v; default: none)
#   DOGFOOD_OUTDIR    if set, each file's full goto-cc output is written to
#                     $DOGFOOD_OUTDIR/<path with / -> _>.txt, and
#                     $DOGFOOD_OUTDIR/results.tsv lists status, seconds,
#                     number of errors and file, one file per line
set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

# Files that are expected to compile cleanly with goto-cc.  When any
# of these emits an error or fails to produce a goto binary, the
# script exits non-zero (intended to be the CI gate).
DOGFOOD_BASELINE=(
  "src/util/irep_hash.cpp"
)

# Default sample size when invoked without --baseline or --expand.
DOGFOOD_SAMPLE_N="${DOGFOOD_SAMPLE_N:-30}"

# Directories covered by --expand.  Historically only src/util; widened
# after hand-dog-fooding of goto-conversion and goto-symex sources found
# distinct front-end bugs (std::optional members, decider callers).
DOGFOOD_DIRS="${DOGFOOD_DIRS:-src/util src/goto-programs src/goto-symex src/langapi src/json src/xmllang}"
DOGFOOD_EXCLUDE="${DOGFOOD_EXCLUDE:--src/}"

GOTO_CC="${GOTO_CC:-$REPO_ROOT/build/bin/goto-cc}"
COMPILE_COMMANDS="${COMPILE_COMMANDS:-$REPO_ROOT/build/compile_commands.json}"
TIMEOUT="${TIMEOUT:-60}"
JOBS="${JOBS:-1}"

# Compile one file: `--worker JOBS_FILE N' compiles the file of line N of
# JOBS_FILE (the file, a tab, and its goto-cc flags quoted for the shell)
# and prints one tab-separated line: status, seconds, number of errors, the
# file, and the first error.  The main invocation below runs the workers
# through xargs, JOBS at a time.
if [ "${1:-}" = "--worker" ]; then
  line=$(sed -n "${3}p" "$2")
  cpp="${line%%$'\t'*}"
  # the flags come from the build's compile commands, quoted by the
  # generator below
  eval "set -- ${line#*$'\t'}"
  out_gb=$(mktemp "${TMPDIR:-/tmp}/dogfood.XXXXXX.gb")
  rm -f "$out_gb"
  start=$(date +%s.%N)
  out=$(
    if [ -n "${DOGFOOD_MEMLIMIT:-}" ]; then ulimit -v "$DOGFOOD_MEMLIMIT"; fi
    timeout "$TIMEOUT" "$GOTO_CC" "$@" -c "$cpp" -o "$out_gb" 2>&1
  )
  exit_code=$?
  seconds=$(awk -v s="$start" -v e="$(date +%s.%N)" 'BEGIN { print e - s }')
  has_gb=$([ -f "$out_gb" ] && echo yes || echo no)
  rm -f "$out_gb"
  if [ -n "${DOGFOOD_OUTDIR:-}" ]; then
    printf '%s\n' "$out" > "$DOGFOOD_OUTDIR/$(echo "$cpp" | tr '/' '_').txt"
  fi
  errors=$(echo "$out" | grep -cE "error:|CONVERSION ERROR|PARSING ERROR")
  first=$(echo "$out" | grep -E "error:|CONVERSION ERROR|PARSING ERROR" \
            | head -1 | sed 's|.*error: ||' | cut -c1-70)
  # SIGSEGV, or SIGABRT (a failed invariant)
  if [ $exit_code -eq 139 ] || [ $exit_code -eq 134 ] ||
     echo "$out" | grep -q "dumped core"; then
    status=CRASH
  elif [ $exit_code -eq 124 ]; then
    status=TIMEOUT
  elif [ "$has_gb" = "yes" ] && [ "$errors" -eq 0 ]; then
    status=OK
  elif [ "$has_gb" = "yes" ]; then
    status=OK_NOISY
  else
    status=FAIL
  fi
  printf '%s\t%.1f\t%s\t%s\t%s\n' \
    "$status" "$seconds" "$errors" "$cpp" "$first"
  exit 0
fi

if [ ! -x "$GOTO_CC" ]; then
  echo "error: goto-cc not found at $GOTO_CC (build first?)" >&2
  exit 2
fi
if [ ! -f "$COMPILE_COMMANDS" ]; then
  echo "error: compile_commands.json not found at $COMPILE_COMMANDS" >&2
  echo "run cmake -S . -B build -DCMAKE_EXPORT_COMPILE_COMMANDS=1 first" >&2
  exit 2
fi

mode="default"
case "${1:-}" in
  --baseline) mode="baseline" ;;
  --expand)   mode="expand"   ;;
  --all)      mode="all"      ;;
  "")         mode="default"  ;;
  *)          echo "usage: $0 [--baseline|--expand|--all]" >&2; exit 2 ;;
esac

# Extract the -I flags that CMake uses for cbmc.  Use irep_hash.cpp as
# representative since every util file compiles with the same set.
INCLUDES=$(python3 - "$COMPILE_COMMANDS" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    cmds = json.load(f)
for c in cmds:
    if c["file"].endswith("/util/irep_hash.cpp"):
        toks = c["command"].split()
        out = [t for t in toks if t.startswith("-I")]
        print(" ".join(out))
        sys.exit(0)
PY
)

collect_files() {
  local n="$1"
  find $DOGFOOD_DIRS -maxdepth 2 -name '*.cpp' -exec wc -l {} + \
    | sort -n \
    | head -"$n" \
    | awk '{print $2}' \
    | grep -v total
}

cd "$REPO_ROOT"

# One line per file: the file, a tab, and its goto-cc flags.
jobs_file=$(mktemp "${TMPDIR:-/tmp}/dogfood_jobs.XXXXXX")
trap 'rm -f "$jobs_file"' EXIT

case "$mode" in
  baseline)
    files=("${DOGFOOD_BASELINE[@]}")
    ;;
  expand)
    if [ -n "${DOGFOOD_FILES:-}" ]; then
      mapfile -t files < <(grep -v '^\s*$' "$DOGFOOD_FILES")
    else
      mapfile -t files < <(find $DOGFOOD_DIRS -name '*.cpp' | sort)
    fi
    ;;
  all)
    files=()
    ;;
  *)
    mapfile -t files < <(collect_files "$DOGFOOD_SAMPLE_N")
    ;;
esac

if [ "$mode" = "all" ]; then
  python3 - "$COMPILE_COMMANDS" "$REPO_ROOT" "$DOGFOOD_EXCLUDE" \
    "${DOGFOOD_FILES:-}" > "$jobs_file" <<'PY'
import json, os, re, shlex, sys
commands, root, exclude, only = sys.argv[1:5]
with open(commands) as f:
    cmds = json.load(f)
wanted = None
if only:
    with open(only) as f:
        wanted = {l.strip() for l in f if l.strip()}
seen = set()
for c in sorted(cmds, key=lambda c: c["file"]):
    path = os.path.normpath(os.path.join(c["directory"], c["file"]))
    if re.search(exclude, path) or path in seen:
        continue
    seen.add(path)
    rel = os.path.relpath(path, root)
    name = rel if not rel.startswith("..") else path
    if wanted is not None and name not in wanted:
        continue
    toks = shlex.split(c["command"]) if "command" in c else c["arguments"]
    flags = []
    i = 0
    while i < len(toks):
        t = toks[i]
        if t in ("-I", "-D", "-isystem", "-include") and i + 1 < len(toks):
            arg = toks[i + 1]
            if t in ("-I", "-isystem", "-include"):
                arg = os.path.normpath(os.path.join(c["directory"], arg))
            flags += [t, arg]
            i += 2
            continue
        if t.startswith("-I") or t.startswith("-isystem"):
            prefix = "-I" if t.startswith("-I") else "-isystem"
            arg = t[len(prefix):]
            flags.append(prefix + os.path.normpath(os.path.join(c["directory"], arg)))
        elif t.startswith("-D") or t.startswith("-std="):
            flags.append(t)
        i += 1
    print(name + "\t" + " ".join(shlex.quote(f) for f in flags))
PY
else
  for f in "${files[@]}"; do
    printf '%s\t-std=c++17 %s\n' "$f" "$INCLUDES" >> "$jobs_file"
  done
fi

results=$(mktemp "${TMPDIR:-/tmp}/dogfood_results.XXXXXX")
trap 'rm -f "$jobs_file" "$results"' EXIT
export GOTO_CC TIMEOUT DOGFOOD_MEMLIMIT DOGFOOD_OUTDIR
if [ -n "${DOGFOOD_OUTDIR:-}" ]; then
  mkdir -p "$DOGFOOD_OUTDIR"
fi

seq 1 "$(wc -l < "$jobs_file")" \
  | xargs -P "$JOBS" -I{} "$0" --worker "$jobs_file" {} \
  | tee "$results" \
  | while IFS=$'\t' read -r status seconds errors file first; do
      case "$status" in
        OK)       echo "OK       $file" ;;
        OK_NOISY) echo "OK_NOISY $file ($errors errors)" ;;
        FAIL)     echo "FAIL     $file: $first" ;;
        TIMEOUT)  echo "TIMEOUT  $file (${seconds}s)" ;;
        CRASH)    echo "CRASH    $file" ;;
      esac
    done

if [ -n "${DOGFOOD_OUTDIR:-}" ]; then
  cut -f1-4 "$results" | sort -t$'\t' -k4 > "$DOGFOOD_OUTDIR/results.tsv"
fi

count() { awk -F'\t' -v s="$1" '$1 == s' "$results" | wc -l; }
total=$(wc -l < "$jobs_file")
echo ""
echo "Dog-food summary (mode=$mode, $total files)"
echo "  OK (clean):  $(count OK)"
echo "  OK (noisy):  $(count OK_NOISY)"
echo "  FAIL:        $(count FAIL)"
echo "  TIMEOUT:     $(count TIMEOUT)"
echo "  CRASH:       $(count CRASH)"

if [ "$mode" = "baseline" ]; then
  failed=$(awk -F'\t' '$1 != "OK" {print $1 ": " $4}' "$results")
  if [ -n "$failed" ]; then
    echo ""
    echo "BASELINE FAILURES:"
    echo "$failed" | sed 's/^/  /'
    exit 1
  fi
fi
exit 0
