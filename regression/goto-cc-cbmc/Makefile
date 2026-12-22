default: tests.log

include ../../src/config.inc
include ../../src/common

ifeq ($(BUILD_ENV_),MSVC)
	exe=../../../src/goto-cc/goto-cl
	is_windows=true
	GCC_ONLY = -X gcc-only
else
	exe=../../../src/goto-cc/goto-cc
	is_windows=false
	GCC_ONLY =
endif

# Tests tagged x86-host need goto-cc, which compiles for the architecture of
# the host, to compile for x86.
ifeq ($(filter x86_64 amd64 i386 i486 i586 i686,$(shell uname -m)),)
  X86_HOST = -X x86-host
endif

test:
	@../test.pl -e -p -c '../chain.sh $(exe) ../../../src/cbmc/cbmc $(is_windows)' $(GCC_ONLY) $(X86_HOST)

tests.log:
	@../test.pl -e -p -c '../chain.sh $(exe) ../../../src/cbmc/cbmc $(is_windows)' $(GCC_ONLY) $(X86_HOST)

clean:
	$(RM) tests.log
	@for dir in *; do \
		if [ -d "$$dir" ]; then \
			cd "$$dir"; \
			$(RM) *.out *.gb; \
			cd ..; \
		fi \
	done
