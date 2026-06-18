default: test-no-p

include ../../src/config.inc
include ../../src/common

ifeq (, $(shell which z3 2>/dev/null))
  NO_Z3 = -X smt-backend
else
  NO_Z3 =
endif

test:
	@../test.pl -e -p -c '../../../src/cprover/cprover' $(NO_Z3)

test-no-p:
	@../test.pl -e -c '../../../src/cprover/cprover' $(NO_Z3)

test-z3:
	@../test.pl -e -p -c '../../../src/cprover/cprover --external-smt2-solver z3' \
		-X broken-smt-backend -X thorough-smt-backend \
		-X broken-z3-smt-backend -X thorough-z3-smt-backend \
		-s z3

clean:
	find . -name '*.out' -execdir $(RM) '{}' \;
	$(RM) tests*.log
