default: test

include ../../src/config.inc
include ../../src/common

test: test.z3 test.cvc5

test.z3:
	@if command -v z3 > /dev/null 2>&1 ; then \
	  ../test.pl -e -p -c "../../../src/cbmc/cbmc --incremental-smt2-solver 'z3 --smt2 -in' --validate-goto-model --validate-ssa-equation" -s z3 ; \
	else \
	  echo "z3 not found on PATH: skipping cbmc-incr-smt2 tests with z3" ; \
	fi

test.cvc5:
	@if command -v cvc5 > /dev/null 2>&1 ; then \
	  ../test.pl -e -p -c "../../../src/cbmc/cbmc --incremental-smt2-solver 'cvc5 --lang=smtlib2.6 --incremental' --validate-goto-model --validate-ssa-equation" -s cvc5 ; \
	else \
	  echo "cvc5 not found on PATH: skipping cbmc-incr-smt2 tests with cvc5" ; \
	fi

tests.log: ../test.pl test

clean:
	find . -name '*.out' -execdir $(RM) '{}' \;
	find . -name '*.smt2' -execdir $(RM) '{}' \;
	$(RM) tests*.log
