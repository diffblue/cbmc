#!/bin/bash
# Check that man pages document values consistent with the implementation.
# This script is intended to be run as part of CI. It uses GNU grep (-P) and
# GNU sort (-V).

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
MAN_DIR="$REPO_ROOT/doc/man"

errors=0

error() {
  echo "ERROR: $*" >&2
  errors=$((errors + 1))
}

# --- Version consistency ---
# The version in each .TH header records the release that the page was last
# updated for. It must not be newer than CBMC_VERSION in src/config.inc. An
# exact match is not required, so that a release does not have to edit every
# page.

CBMC_VERSION=$(grep '^CBMC_VERSION' "$REPO_ROOT/src/config.inc" | \
  sed 's/.*= *//') || true

if [ -z "$CBMC_VERSION" ]; then
  error "Could not extract CBMC_VERSION from src/config.inc"
else
  for manfile in "$MAN_DIR"/*.1; do
    name=$(basename "$manfile" .1)
    # Extract version from .TH source string, e.g. "cbmc-6.8.0"
    th_version=$(head -1 "$manfile" | grep -oP '\d+\.\d+\.\d+' || true)
    if [ -z "$th_version" ]; then
      error "$name.1: no version found in .TH header"
    elif [ "$(printf '%s\n' "$th_version" "$CBMC_VERSION" | sort -V | \
              tail -1)" != "$CBMC_VERSION" ]; then
      error "$name.1: .TH version ($th_version) is newer than" \
        "CBMC_VERSION ($CBMC_VERSION)"
    fi
  done
fi

# --- Date format ---
# The .TH date must be parseable by mandoc, i.e. use "Month Day, Year" format.
# Pages may have different dates: each records when that page last changed.

for manfile in "$MAN_DIR"/*.1; do
  name=$(basename "$manfile" .1)
  # Extract the date field (third argument to .TH)
  th_date=$(head -1 "$manfile" | sed 's/.*"1" "//;s/".*//')
  if [ -z "$th_date" ]; then
    error "$name.1: no date found in .TH header"
    continue
  fi
  # Verify the date contains a day number (mandoc requirement)
  if ! echo "$th_date" | grep -qP '^\w+ \d+, \d{4}$'; then
    error "$name.1: .TH date \"$th_date\" is not in" \
      "\"Month Day, Year\" format required by mandoc"
  fi
done

# --- .TH name matches filename ---
# The name in .TH must be the uppercase version of the filename.

for manfile in "$MAN_DIR"/*.1; do
  name=$(basename "$manfile" .1)
  expected=$(echo "$name" | tr '[:lower:]' '[:upper:]')
  th_name=$(head -1 "$manfile" | awk '{print $2}')
  if [ "$th_name" != "$expected" ]; then
    error "$name.1: .TH name ($th_name) does not match expected ($expected)"
  fi
done

# --- Required sections ---
# Every man page must have at least NAME, SYNOPSIS, DESCRIPTION, and BUGS.

for manfile in "$MAN_DIR"/*.1; do
  name=$(basename "$manfile" .1)
  for section in NAME SYNOPSIS DESCRIPTION BUGS; do
    if ! grep -qE "^\.SH \"?$section\"?\$" "$manfile"; then
      error "$name.1: missing required section $section"
    fi
  done
done

# --- NAME section format ---
# The NAME section must follow "toolname \- short description" format
# for whatis(1)/apropos(1) compatibility.

for manfile in "$MAN_DIR"/*.1; do
  name=$(basename "$manfile" .1)
  name_line=$(awk '/^\.SH NAME/{getline; print; exit}' "$manfile")
  # Must contain " \- " separator (roff NAME convention)
  if ! echo "$name_line" | grep -q ' \\- '; then
    error "$name.1: NAME line does not use \"\\-\" separator:" \
      "\"$name_line\""
  fi
  # The tool name (with \- unescaped) should match the filename
  tool_in_name=$(echo "$name_line" | sed 's/ \\-.*//' | sed 's/\\-/-/g')
  if [ "$tool_in_name" != "$name" ]; then
    error "$name.1: tool name in NAME section ($tool_in_name)" \
      "does not match filename ($name)"
  fi
done

# --- SEE ALSO cross-references ---
# Every man page referenced in SEE ALSO with section (1) should have a
# corresponding .1 file in doc/man/.

for manfile in "$MAN_DIR"/*.1; do
  name=$(basename "$manfile" .1)
  # Extract tool names from SEE ALSO that reference section 1
  # Both ".BR name (1)" and inline "\fBname\fR(1)" references are recognised.
  refs=$(awk '/^\.SH "?SEE ALSO"?$/{found=1; next}
              found && /^\.SH/{exit} found' "$manfile" |
    grep -oP '[\w\\-]+ ?\(1\)' |
    sed 's/\\f[BIRP]//g;s/\\-/-/g;s/ \?(1)//' || true)
  for ref in $refs; do
    # Only check our own tools (skip system commands like gcc, as, ld, gdb)
    own='^(goto-|cbmc|cprover|crangler|janalyzer|jbmc|jdiff|memory-analyzer'
    own+='|symtab2gb)'
    if echo "$ref" | grep -qP "$own" && [ ! -f "$MAN_DIR/$ref.1" ]; then
      error "$name.1: SEE ALSO references $ref(1) but" \
        "doc/man/$ref.1 does not exist"
    fi
  done
done

# --- Exit codes ---
# The EXIT STATUS section of each listed page must document exactly the exit
# codes below, in this order. The constants in src/util/exit_codes.h do not
# say which condition yields which code: cbmc, for example, reports parse and
# type errors with CPROVER_EXIT_EXCEPTION (6), and unknown options with
# EX_USAGE from <sysexits.h> (64, or 1 on Windows). The expected codes are
# therefore listed per tool. Update an entry together with the man page when
# a tool's exit codes change; regression tests such as
# regression/cbmc/bad_option check the codes the tools actually return.

declare -A EXPECTED_EXIT_CODES=(
  [cbmc]="0 1 5 6 10 64"
  [cprover]="0 1 2 6 10"
  [goto-analyzer]="0 1 6 64"
  [goto-cc]="0 1"
  [goto-instrument]="0 1 6 10 64"
  [jbmc]="0 1 5 6 10 64"
)

for manfile in "$MAN_DIR"/*.1; do
  name=$(basename "$manfile" .1)
  documented=$(awk '
    /^\.SH "?EXIT STATUS"?$/ { found = 1; next }
    found && /^\.SH/ { exit }
    found && /^\.B [0-9]+$/ { printf "%s%s", sep, $2; sep = " " }
  ' "$manfile")
  if [ -z "${EXPECTED_EXIT_CODES[$name]+set}" ]; then
    if [ -n "$documented" ]; then
      error "$name.1: documents exit codes ($documented), but" \
        "EXPECTED_EXIT_CODES in $(basename "$0") has no entry for $name"
    fi
  elif [ "$documented" != "${EXPECTED_EXIT_CODES[$name]}" ]; then
    error "$name.1: EXIT STATUS documents exit codes \"$documented\"," \
      "expected \"${EXPECTED_EXIT_CODES[$name]}\""
  fi
done

# --- Documented defaults ---
# Print the .TP entry (tag and description) that documents option $2 in man
# page $1, up to the next .TP, .TQ, .SS or .SH. The tag line must start with
# the option, e.g. \fB\-\-object\-bits\fR for --object-bits.
option_entry() {
  local tag
  tag='\fB'$(printf '%s' "$2" | sed 's/-/\\-/g')'\fR'
  # Pass the tag via the environment: awk -v would interpret the backslashes.
  TAG="$tag" awk '
    found && /^\.(TP|TQ|SS|SH)( |$)/ { exit }
    prev == ".TP" && index($0, ENVIRON["TAG"]) == 1 { found = 1 }
    found { print }
    { prev = $0 }
  ' "$1"
}

# Succeed if the .TP entry of option $2 in man page $1 says "default is $3".
documents_default() {
  option_entry "$1" "$2" | grep -qE "default is $3([^0-9]|\$)"
}

# --- Default object bits ---
# Extract default_object_bits from src/util/config.h and verify man pages.

CONFIG_H="$REPO_ROOT/src/util/config.h"

# C/C++ default (from ansi_c struct)
C_DEFAULT=$(sed -n '/struct ansi_ct/,/^  } ansi_c;/p' "$CONFIG_H" | \
  grep 'default_object_bits' | head -1 | grep -o '[0-9]\+') || true
# Java default
JAVA_DEFAULT=$(sed -n '/struct javat/,/^  } java;/p' "$CONFIG_H" | \
  grep 'default_object_bits' | head -1 | grep -o '[0-9]\+') || true

CBMC_MAN="$MAN_DIR/cbmc.1"
JBMC_MAN="$MAN_DIR/jbmc.1"

if [ -n "$C_DEFAULT" ]; then
  if ! documents_default "$CBMC_MAN" --object-bits "$C_DEFAULT"; then
    error "cbmc.1: --object-bits default ($C_DEFAULT)" \
      "not documented or mismatched"
  fi
else
  error "Could not extract C/C++ default_object_bits from config.h"
fi

if [ -n "$JAVA_DEFAULT" ]; then
  if ! documents_default "$JBMC_MAN" --object-bits "$JAVA_DEFAULT"; then
    error "jbmc.1: --object-bits default ($JAVA_DEFAULT)" \
      "not documented or mismatched"
  fi
else
  error "Could not extract Java default_object_bits from config.h"
fi

# --- Default max field sensitivity array size ---

MAGIC_H="$REPO_ROOT/src/util/magic.h"
FIELD_SENS_DEFAULT=$(grep 'DEFAULT_MAX_FIELD_SENSITIVITY_ARRAY_SIZE' \
  "$MAGIC_H" | grep -o '[0-9]\+') || true

if [ -n "$FIELD_SENS_DEFAULT" ]; then
  for manpage in cbmc jbmc; do
    MANFILE="$MAN_DIR/${manpage}.1"
    if ! documents_default "$MANFILE" --max-field-sensitivity-array-size \
        "$FIELD_SENS_DEFAULT"; then
      error "$manpage.1: --max-field-sensitivity-array-size default" \
        "($FIELD_SENS_DEFAULT) not documented or mismatched"
    fi
  done
else
  error "Could not extract DEFAULT_MAX_FIELD_SENSITIVITY_ARRAY_SIZE" \
    "from magic.h"
fi

# --- Man page coverage ---
# Every tool that is installed (install(TARGETS ...)) should have a man page.
#
# We derive the tool name from the install(TARGETS <name> ...) argument rather
# than the first add_executable(), as the latter may be a helper target.
# Residual assumption: the installed target name matches the man-page basename
# (doc/man/<target>.1). Targets that rename their binary via OUTPUT_NAME or
# set_target_properties are not handled; add an explicit mapping here should
# such a case arise.

for cmakefile in "$REPO_ROOT"/src/*/CMakeLists.txt \
                 "$REPO_ROOT"/jbmc/src/*/CMakeLists.txt; do
  [ -f "$cmakefile" ] || continue
  # Only consider directories that install an executable
  grep -q 'install(TARGETS' "$cmakefile" || continue
  tool=$(grep -oE 'install\(TARGETS[[:space:]]+[A-Za-z0-9_.-]+' "$cmakefile" \
    | head -1 | awk '{print $NF}') || true
  [ -z "$tool" ] && continue
  # Only check executables: skip installed libraries (add_library targets).
  # Join all lines first, as the target name may be followed by a newline.
  tr '\n' ' ' < "$cmakefile" | \
    grep -qE "add_executable\([[:space:]]*${tool}[[:space:]]" || continue
  if [ ! -f "$MAN_DIR/$tool.1" ]; then
    error "$tool: installed executable has no man page" \
      "at doc/man/$tool.1"
  fi
done

# --- Man page installation ---
# Every man page must be installed by a CMake rule of the form
#   install(DIRECTORY ${CMAKE_SOURCE_DIR}/doc/man/ ...
#     FILES_MATCHING PATTERN "<glob>")    (or REGEX "<regex>")
# in one of the CMakeLists.txt files that refer to doc/man/.

rule_re='FILES_MATCHING[[:space:]]+(PATTERN|REGEX)[[:space:]]+"[^"]+"'
man_rules=$(grep -lZ 'doc/man/' "$REPO_ROOT"/src/*/CMakeLists.txt \
              "$REPO_ROOT"/jbmc/src/*/CMakeLists.txt | xargs -0 cat |
            tr '\n' ' ' | grep -oE "$rule_re" |
            sed -E 's/[[:space:]]+/ /g') || true

man_globs=()
man_regexes=()
while IFS= read -r rule; do
  value=${rule#* \"}
  value=${value%\"}
  case "$rule" in
    *PATTERN*) man_globs+=("$value") ;;
    *REGEX*) man_regexes+=("$value") ;;
  esac
done <<< "$man_rules"

for manfile in "$MAN_DIR"/*.1; do
  page=$(basename "$manfile")
  installed=false
  for glob in "${man_globs[@]}"; do
    # $glob is unquoted so that it is matched as a pattern.
    if [[ "$page" == $glob ]]; then installed=true; fi
  done
  for regex in "${man_regexes[@]}"; do
    if [[ "$page" =~ $regex ]]; then installed=true; fi
  done
  if [ "$installed" = false ]; then
    error "$page: not installed by any FILES_MATCHING rule for doc/man/" \
      "in src/*/CMakeLists.txt or jbmc/src/*/CMakeLists.txt"
  fi
done

# --- Summary ---
if [ "$errors" -gt 0 ]; then
  echo "FAILED: $errors error(s) found in man page consistency checks" >&2
  exit 1
else
  echo "PASSED: all man page consistency checks passed"
  exit 0
fi
