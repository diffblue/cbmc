default: tests.log

include ../../src/config.inc
include ../../src/common

# The preprocessors of the tests are shell scripts, which the Windows
# implementation of run() cannot execute.
ifneq ($(filter MSVC MinGW,$(BUILD_ENV_)),)
test:

tests.log: ../test.pl

else
test:
	@../test.pl -e -p -c '../chain.sh ../../../src/cbmc/cbmc'

tests.log: ../test.pl
	@../test.pl -e -p -c '../chain.sh ../../../src/cbmc/cbmc'
endif

clean:
	find . -name '*.out' -execdir $(RM) '{}' \;
	$(RM) tests.log
