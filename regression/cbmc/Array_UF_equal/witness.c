int nondet_int();
int b[4];

int main()
{
  int x = nondet_int();
  int a[4] = {x};
  b[0] = x;
  __CPROVER_assert(__CPROVER_equal(a, b), "equal");

  return 0;
}
