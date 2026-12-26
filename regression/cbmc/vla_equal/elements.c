unsigned nondet_unsigned();

int main()
{
  unsigned n = nondet_unsigned();
  __CPROVER_assume(n > 0);

  // x and y have types with different size symbols
  int x[n];
  int y[n];
  __CPROVER_assert(
    !__CPROVER_equal(x, y) || x[n - 1] == y[n - 1], "equal: same elements");
  __CPROVER_assert(
    !__CPROVER_array_equal(y, x) || x[n - 1] == y[n - 1],
    "array_equal: same elements");
  __CPROVER_assert(!__CPROVER_equal(x, y), "x and y may be equal");

  return 0;
}
