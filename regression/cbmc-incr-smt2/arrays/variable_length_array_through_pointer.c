int nondet_int();

int main()
{
  unsigned n = 2;
  char a[n];
  char b[n];
  char *p = nondet_int() ? a : b;
  p[1] = 5;
  __CPROVER_assert(a[1] == 5 || b[1] == 5, "one-dimensional");

  int m[n][2];
  int *q = nondet_int() ? &m[0][1] : &m[1][0];
  *q = 7;
  __CPROVER_assert(m[0][1] == 7 || m[1][0] == 7, "two-dimensional");

  __CPROVER_assert(a[1] == 5, "expected to fail");
  return 0;
}
