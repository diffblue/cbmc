default: tests.log

include ../../src/config.inc
include ../../src/common

ifeq ($(BUILD_ENV_),MSVC)
test:

tests.log: ../test.pl

else
ifeq ($(BUILD_ENV_),OSX)
  # Hybrid binaries on macOS are not ELF files, and ld is not GNU ld.
  not_gnu_ld = -X gnu-ld-only
endif

tools = ../../../src/goto-cc/goto-cc \
	../../../src/cbmc/cbmc \
	../../../src/goto-instrument/goto-instrument

test:
	@../test.pl -e -p -c '../chain.sh $(tools)' $(not_gnu_ld)

tests.log: ../test.pl
	@../test.pl -e -p -c '../chain.sh $(tools)' $(not_gnu_ld)
endif

clean:
	find . -name '*.out' -execdir $(RM) '{}' \;
	find . -name work -type d -prune -exec $(RM) -r '{}' \;
	$(RM) tests.log
