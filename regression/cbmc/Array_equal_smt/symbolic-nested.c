unsigned nondet_unsigned();
int main()
{
  unsigned n = nondet_unsigned();
  __CPROVER_assume(n > 0 && n <= 2);
  typedef int TA[n][2];
  TA a, b;
  __CPROVER_assume(a[0][0] == b[0][0] && a[0][1] == b[0][1]);
  __CPROVER_assert(__CPROVER_equal(a, b), "a[1] and b[1] may differ");
  __CPROVER_assume(n < 2 || (a[1][0] == b[1][0] && a[1][1] == b[1][1]));
  __CPROVER_assert(__CPROVER_equal(a, b), "equal now");
  return 0;
}
