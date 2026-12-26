int main()
{
  unsigned n;
  int a[10];
  __CPROVER_assume(n <= 10);

  // clang-format off
  _Bool zero = __CPROVER_forall { unsigned j; j < n ==> a[j] == 0 };
  // clang-format on

  // `a` is unconstrained, so this fails: the witness of a false quantifier
  // is found, also when the quantifier is asserted through a variable.
  __CPROVER_assert(zero, "all elements below n are zero");
  return 0;
}
