int main()
{
  unsigned k;
  __CPROVER_assume(k < 4);
  int x[4], y[5];
  __CPROVER_assume(y[k + 1] == 1);
  __CPROVER_assert(!__CPROVER_array_equal(x, y + 1) || x[k] == 1, "x[k] == 1");
  __CPROVER_assert(
    !__CPROVER_array_equal(x, y + 1), "x and y + 1 may be equal");

  return 0;
}
