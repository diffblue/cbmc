struct S
{
  int a[2];
};

int main()
{
  struct S s[2];
  unsigned n, j, k;
  __CPROVER_assume(j < 2 && n <= 2);

  // The array is a member of an element of an array of structs.
  // clang-format off
  __CPROVER_assume(
    __CPROVER_forall { unsigned i; i < n ==> s[j].a[i] == 0 });
  // clang-format on

  __CPROVER_assume(k < n);
  __CPROVER_assert(s[j].a[k] == 0, "an element below n is zero");
  return 0;
}
