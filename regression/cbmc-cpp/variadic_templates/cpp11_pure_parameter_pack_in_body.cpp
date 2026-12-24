// N5008 [temp.variadic]/5,10: `U... args` is a function parameter pack whose
// number of elements is the number of arguments provided; `sizeof...(U)` is
// that count.  Instantiating `count_args<int, int>` therefore yields 2.
//
// When a call to such a variadic function template appears in a function
// body other than main's, it is type-checked with the deferred function
// bodies rather than constant-folded.  Instantiating the callee there with a
// parameter pack of two or more elements must succeed even though a
// multi-element type pack has no single scalar binding (one would collapse
// pack expansions and sizeof...); sizeof...(U) counts all elements.  If the
// instantiation fails, the enclosing body is discarded and the call returns
// a nondet value.
//
// Assertion 1 SUCCEEDs (the pack has 2 elements); assertion 2 (a wrong value)
// FAILs, proving the assertions are evaluated non-vacuously.

template <typename... U>
int count_args(U...)
{
  return (int)sizeof...(U);
}

// Called from a non-main function body, so it is resolved with the deferred
// function bodies.
int wrapper(int a, int b)
{
  return count_args(a, b);
}

int main()
{
  int n = wrapper(3, 4);
  __CPROVER_assert(n == 2, "function parameter pack has two elements");
  __CPROVER_assert(n == 3, "WRONG (must FAIL)");
  return 0;
}
