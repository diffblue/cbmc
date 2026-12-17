int main()
{
  unsigned n, m;
  int a[4][4];
  __CPROVER_assume(n <= 4 && m <= 4);

  // Nested quantifiers whose ranges are not constant: the outer one is
  // instantiated at the rows the program reads, and each instance's inner
  // quantifier at the columns.
  // clang-format off
  _Bool zero = __CPROVER_forall { unsigned i; i < n ==>
    __CPROVER_forall { unsigned j; j < m ==> a[i][j] == 0 } };
  // clang-format on
  __CPROVER_assume(zero);

  unsigned k, l;
  __CPROVER_assume(k < n && l < m);
  __CPROVER_assert(a[k][l] == 0, "an element below n and m is zero");
  return 0;
}
