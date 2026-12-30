# For the best possible utilisation of multiple cores when
# running tests in parallel, it is important that these directories are
# listed with decreasing runtimes (i.e. longest running at the top)
DIRS = cbmc-shadow-memory \
       cbmc \
       cbmc-library \
       cprover \
       crangler \
       goto-analyzer \
       ansi-c \
       goto-instrument \
       cpp \
       cbmc-concurrency \
       cbmc-cover \
       cbmc-incr-oneloop \
       cbmc-incr-smt2 \
       cbmc-incr \
       cbmc-output-file \
       cbmc-with-incr \
       array-refinement-with-incr \
       goto-instrument-chc \
       goto-instrument-json \
       goto-instrument-wmm-core \
       goto-instrument-typedef \
       goto-inspect \
       smt2_solver \
       smt2_strings \
       strings \
       invariants \
       goto-diff \
       test-script \
       goto-analyzer-taint \
       goto-bmc/goto-bmc-symex-ready-goto \
       goto-bmc/goto-bmc-non-symex-ready-goto \
       goto-bmc \
       goto-gcc \
       goto-cl \
       goto-cc-cbmc \
       cbmc-cpp \
       goto-cc-goto-analyzer \
       goto-analyzer-simplify \
       statement-list \
       systemc \
       contracts \
       contracts-dfcc \
       goto-synthesizer \
       acceleration \
       k-induction \
       goto-harness \
       goto-harness-multi-file-project \
       goto-cc-file-local \
       goto-cc-multi-file \
       goto-cc-regression-gh-issue-5380 \
       linking-goto-binaries \
       symtab2gb \
       solver-hardness \
       goto-ld \
       goto-cc-hybrid \
       cbmc-fake-preprocessor \
       validate-trace-xml-schema \
       cbmc-primitives \
       goto-interpreter \
       cbmc-sequentialization \
       cpp-linter \
       catch-framework \
       libcprover-cpp \
       book-examples \
       # Empty last line

ifndef WITH_MEMORY_ANALYZER
  ifeq ($(OS),Windows_NT)
    WITH_MEMORY_ANALYZER = 0
  else
    detected_OS := $(shell sh -c 'uname 2>/dev/null || echo Unknown')
    detected_ARCH := $(shell sh -c 'uname -m 2>/dev/null || echo Unknown')
    ifeq ($(filter-out Linux_x86_64 Linux_i386,$(detected_OS)_$(detected_ARCH)),)
      WITH_MEMORY_ANALYZER = 1
    else
      WITH_MEMORY_ANALYZER = 0
    endif
  endif
endif

# The tests in cbmc-orphan-solver rely on the parent death signal that
# piped_processt requests on Linux (PR_SET_PDEATHSIG) and FreeBSD
# (PROC_PDEATHSIG_CTL). They have only been run on Linux; CMakeLists.txt adds
# them on Linux only as well.
ifneq ($(OS),Windows_NT)
  ifeq ($(shell sh -c 'uname 2>/dev/null'),Linux)
    DIRS += cbmc-orphan-solver
  endif
endif

ifeq ($(WITH_MEMORY_ANALYZER),1)
  DIRS += snapshot-harness \
          memory-analyzer \
          extract_type_header
endif

# Run all test directories in sequence
.PHONY: test
test:
	@for dir in $(DIRS); do \
		$(MAKE) "$$dir" || exit 1; \
	done;

# Pattern to execute a single test suite directory
.PHONY: $(DIRS)
$(DIRS):
	@echo "Running $@..." ;
	$(MAKE) -C "$@" test || exit 1;

# Run all test directories using GNU Parallel
.PHONY: test-parallel
.NOTPARALLEL: test-parallel
test-parallel:
	@echo "Building with $(JOBS) jobs"
	parallel \
		--halt soon,fail=1 \
		--tag \
		--tagstring '{#}:' \
		--linebuffer \
		--jobs $(JOBS) \
		$(MAKE) "{}" \
		::: $(DIRS)

# Run all test directories in parallel when invoked with make -j<N>
# (no GNU Parallel needed).
# Example: make -j8 test-parallel-jobs
# Without -j, the directories will run sequentially.
PARALLEL_DIRS = $(addprefix parallel__,$(DIRS))
.PHONY: test-parallel-jobs $(PARALLEL_DIRS)
test-parallel-jobs: $(PARALLEL_DIRS)
$(PARALLEL_DIRS): parallel__%:
	@echo "Running $*..."
	$(MAKE) -C "$*" test


.PHONY: clean
clean:
	@for dir in $(DIRS); do \
		$(MAKE) -C "$$dir" clean; \
	done;
	$(RM) tests.log
