# Options for test.pl that exclude the tests tagged z3 or cvc5 when the
# respective solver is not found on the PATH.
SOLVER_EXCLUSIONS =
ifeq ($(shell command -v z3 > /dev/null 2>&1 && echo found),)
  SOLVER_EXCLUSIONS += -X z3
  $(info z3 not found on PATH: skipping tests that require z3)
endif
ifeq ($(shell command -v cvc5 > /dev/null 2>&1 && echo found),)
  SOLVER_EXCLUSIONS += -X cvc5
  $(info cvc5 not found on PATH: skipping tests that require cvc5)
endif
