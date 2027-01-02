#!/usr/bin/env bash

# Report the removals that include-what-you-use suggests for the files that a
# pull request modifies, and fail if there are any. For a pull request,
# actions/checkout checks out a merge commit whose first parent is the base
# branch, so the pull request modifies the files that differ between HEAD^1
# and HEAD. This needs a checkout of depth 2 or more.
#
# Removals that include-what-you-use suggests for other files are only
# counted: they are in the full output, which the job log shows, but should
# not fail a pull request that does not touch those files. MiniSat (which the
# build downloads into minisat2-src/) and the libraries vendored in
# third-party/ are not our code, and are ignored.
#
# Usage: pull-request-check-iwyu.sh <output of iwyu_tool>

set -e

includes=$1
root=$(git rev-parse --show-toplevel)
summary=${GITHUB_STEP_SUMMARY:-/dev/null}

changed=$(mktemp)
findings=$(mktemp)
others=$(mktemp)
trap 'rm -f "$changed" "$findings" "$others"' EXIT

if ! grep -q '^The full include-list for ' "$includes" ; then
  echo "$includes has no output from include-what-you-use"
  exit 1
fi

git diff --name-only --diff-filter=d HEAD^1 HEAD > "$changed"

# include-what-you-use lists the removals for a file after the line
# "<absolute path> should remove these lines:", one per line, as in
# "- #include <foo.h>  // lines 12-12". A header may be listed once for each
# source file that is associated with it.
awk -v root="$root/" -v others="$others" '
  FNR == NR { changed[$0] = 1; next }
  / should remove these lines:$/ {
    file = $1
    if(index(file, root) == 1)
      file = substr(file, length(root) + 1)
    next
  }
  /^The full include-list for / { file = ""; next }
  /^- / && file != "" && file !~ /(^|\/)minisat2-src\// &&
  file !~ /^third-party\// {
    text = substr($0, 3)
    line = ""
    if(match(text, /  \/\/ lines [0-9]+-[0-9]+$/))
    {
      line = substr(text, RSTART + 11)
      sub(/-.*/, "", line)
      text = substr(text, 1, RSTART - 1)
    }
    key = file ":" line ":" text
    if(key in seen)
      next
    seen[key] = 1
    if(file in changed)
      print file "\t" line "\t" text
    else
      print file > others
  }' "$changed" "$includes" > "$findings"

other_removals=$(wc -l < "$others")
other_files=$(sort -u "$others" | wc -l)

{
  echo "### include-what-you-use"
  echo
  if [ -s "$findings" ] ; then
    echo "include-what-you-use suggests removing these lines from files that" \
      "this pull request modifies:"
    echo
    awk -F '\t' '{
      printf "- `%s`, line %s", $1, $2
      if($3 != "")
        printf ": `%s`", $3
      printf "\n"
    }' "$findings"
    echo
    echo "Remove them, or, where include-what-you-use is wrong, mark them" \
      "\`// IWYU pragma: keep\`."
  else
    echo "include-what-you-use suggests no removals in the files that this" \
      "pull request modifies."
  fi
  if [ "$other_removals" -gt 0 ] ; then
    echo
    echo "In files that this pull request does not modify, it suggests" \
      "$other_removals removals in $other_files files; see the job log."
  fi
} | tee -a "$summary"

if [ -s "$findings" ] ; then
  exit 1
fi
