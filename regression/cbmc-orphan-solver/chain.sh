#!/bin/sh
# Chain script for the orphan solver process tests.
# test.pl runs it in the directory of the test, passing the path of cbmc as
# $1, the options of the test (the signal to send to cbmc) as $2, and the test
# input file as $3.
exec "$(dirname "$0")/test_orphan.sh" "$1" "$2"
