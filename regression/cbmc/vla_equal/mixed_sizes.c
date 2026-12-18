unsigned nondet_unsigned();

int main()
{
  unsigned n = nondet_unsigned();
  unsigned k = nondet_unsigned();
  __CPROVER_assume(n > 1 && n < 100 && k < n - 1);

  int a[n];
  int b[n - 1];
  int c[3];
  // a is compared with an array of constant size, b with part of a
  __CPROVER_assert(
    !__CPROVER_equal(a, c) || a[k] == c[k], "equal: constant size");
  __CPROVER_assert(
    !__CPROVER_array_equal(b, a + 1) || b[k] == a[k + 1], "array_equal: part");
  __CPROVER_assert(
    !__CPROVER_array_equal(b, a + 1), "b and a + 1 may be equal");

  return 0;
}
