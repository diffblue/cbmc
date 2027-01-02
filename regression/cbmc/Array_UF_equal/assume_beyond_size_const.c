#define N 65
int a[N];
int b[N];
int nondet_int();

int main()
{
  int y = nondet_int();
  __CPROVER_array_set(a, 0);
  __CPROVER_array_set(b, 1);
  for(int i = 0; i < N; ++i)
  {
    a[i] = y;
    b[i] = y;
  }
  int k = nondet_int();
  __CPROVER_assume(k == N);
  int x = nondet_int();
  int r = 0;
  // not reachable, but k becomes an index of the array theory
  if(x > 0 && x < 0)
    r = a[k];
  __CPROVER_assume(__CPROVER_equal(a, b));
  __CPROVER_assert(0, "reachable");

  return r;
}
