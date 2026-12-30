int nondet_int();
unsigned nondet_unsigned();
int main()
{
  unsigned n = nondet_unsigned();
  __CPROVER_assume(n >= 1 && n <= 2);
  int a[n];
  __CPROVER_array_set(a, 0);
  unsigned w = nondet_unsigned();
  __CPROVER_assume(w < n);
  a[w] = nondet_int();
  unsigned i = nondet_unsigned();
  unsigned j = nondet_unsigned();
  __CPROVER_assume(i == j && i >= n && i < 4);
  __CPROVER_assert(a[i] == a[j], "the same element");
  __CPROVER_assert(a[i] == 0, "beyond the size");
  return 0;
}
