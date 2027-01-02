int nondet_int();
unsigned nondet_unsigned();
int main()
{
  unsigned n = nondet_unsigned();
  __CPROVER_assume(n >= 1 && n <= 2);
  typedef int T[n];
  T a, b;
  __CPROVER_array_set(a, 0);
  __CPROVER_array_set(b, 0);
  unsigned w = nondet_unsigned();
  __CPROVER_assume(w < n);
  int x = nondet_int();
  a[w] = x;
  __CPROVER_assume(__CPROVER_equal(a, b));
  __CPROVER_assert(x == 0, "b[w] is 0");
  return 0;
}
