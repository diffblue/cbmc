default: tests.log

include ../../src/config.inc
include ../../src/common

GOTO_CC_EXE=../../../src/goto-cc/goto-cc
CBMC_EXE=../../../src/cbmc/cbmc

ifeq ($(BUILD_ENV_),MSVC)
	GOTO_CC_EXE=../../../src/goto-cc/goto-cl
	is_windows=true
	GCC_ONLY = -X gcc-only
else
	GOTO_CC_EXE=../../../src/goto-cc/goto-cc
	is_windows=false
	GCC_ONLY =
endif

test:
	@../test.pl -e -p -c "../chain.sh $(GOTO_CC_EXE) $(CBMC_EXE) $(is_windows)" $(GCC_ONLY)

tests.log: ../test.pl
	@../test.pl -e -p -c "../chain.sh $(GOTO_CC_EXE) $(CBMC_EXE) $(is_windows)" $(GCC_ONLY)

clean:
	find . -name '*.out' -execdir $(RM) '{}' \;
	find . -name '*.gb' -execdir $(RM) {} \;
	$(RM) tests.log
