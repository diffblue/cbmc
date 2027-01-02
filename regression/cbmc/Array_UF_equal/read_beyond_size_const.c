#define N 65
int nondet_int();
unsigned nondet_unsigned();
int main()
{
  int a[N];
  __CPROVER_array_set(a, 0);
  unsigned w = nondet_unsigned();
  __CPROVER_assume(w < N);
  a[w] = nondet_int();
  unsigned i = nondet_unsigned();
  unsigned j = nondet_unsigned();
  __CPROVER_assume(i == j && i >= N && i < N + 4);
  __CPROVER_assert(a[i] == a[j], "the same element");
  __CPROVER_assert(a[i] == 0, "beyond the size");
  return 0;
}
