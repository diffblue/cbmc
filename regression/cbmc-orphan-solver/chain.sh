#!/bin/sh
# Chain script for the orphan solver process tests.
# test.pl runs it in the directory of the test, passing the path of cbmc as
# $1, followed by the options of the test and the test input file.
exec "$(dirname "$0")/test_orphan.sh" "$1"
