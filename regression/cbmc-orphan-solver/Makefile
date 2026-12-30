default: tests.log

include ../../src/config.inc
include ../../src/common

test:
	@../test.pl -e -p -c '../chain.sh ../../../src/cbmc/cbmc'

tests.log: ../test.pl test

clean:
	$(RM) tests.log
	$(RM) */*.out

