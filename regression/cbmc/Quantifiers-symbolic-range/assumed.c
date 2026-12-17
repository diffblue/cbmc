int main()
{
  unsigned n;
  int a[10];
  __CPROVER_assume(n <= 10);

  // The range is not constant: the SAT back end instantiates the assumed
  // quantifier at the indices the program reads `a` at.
  // clang-format off
  _Bool zero = __CPROVER_forall { unsigned j; j < n ==> a[j] == 0 };
  // clang-format on
  __CPROVER_assume(zero);

  unsigned k;
  __CPROVER_assume(k < n);
  __CPROVER_assert(a[k] == 0, "an element below n is zero");
  return 0;
}
