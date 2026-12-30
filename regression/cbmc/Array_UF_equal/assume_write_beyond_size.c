unsigned nondet_unsigned();
int main()
{
  unsigned n = nondet_unsigned();
  __CPROVER_assume(n >= 1 && n <= 2);
  typedef int T[n];
  T a, b;
  __CPROVER_array_set(a, 0);
  __CPROVER_array_set(b, 0);
  unsigned k = nondet_unsigned();
  __CPROVER_assume(k == n);
  a[k] = 1; // out of bounds: undefined behaviour
  b[k] = 2; // out of bounds: undefined behaviour
  __CPROVER_assume(__CPROVER_equal(a, b));
  __CPROVER_assert(0, "reachable");
  return 0;
}
