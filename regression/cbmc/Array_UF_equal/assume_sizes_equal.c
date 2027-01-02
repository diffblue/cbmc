int nondet_int();
unsigned nondet_unsigned();
int main()
{
  unsigned n = nondet_unsigned();
  unsigned m = nondet_unsigned();
  __CPROVER_assume(n >= 1 && n <= 2 && m >= 1 && m <= 2);
  int a[n];
  int c[m];
  int y = nondet_int();
  __CPROVER_array_set(a, 0);
  __CPROVER_array_set(c, 1);
  for(unsigned i = 0; i < n; ++i)
    a[i] = y;
  for(unsigned i = 0; i < m; ++i)
    c[i] = y;
  __CPROVER_assume(__CPROVER_equal(a, c));
  __CPROVER_assert(n == m, "equal arrays have equal sizes");
  return 0;
}
