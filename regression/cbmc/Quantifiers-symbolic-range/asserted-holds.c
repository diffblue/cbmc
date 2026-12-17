int main()
{
  unsigned n;
  int a[10] = {0};
  __CPROVER_assume(n <= 10);

  // clang-format off
  _Bool zero = __CPROVER_forall { unsigned j; j < n ==> a[j] == 0 };
  // clang-format on
  __CPROVER_assert(zero, "all elements below n are zero");
  return 0;
}
