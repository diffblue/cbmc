int nondet_int();
unsigned nondet_unsigned();

int main()
{
  unsigned n = nondet_unsigned();
  __CPROVER_assume(n >= 1 && n <= 2);
  typedef int T[n];
  T a, b;
  int y = nondet_int();
  __CPROVER_array_set(a, 0);
  __CPROVER_array_set(b, 1);
  for(unsigned i = 0; i < n; ++i)
  {
    a[i] = y;
    b[i] = y;
  }
  __CPROVER_assert(!__CPROVER_equal(a, b), "a and b differ");
  __CPROVER_assert(__CPROVER_equal(a, b), "a and b are equal");

  return 0;
}
