int nondet_int();

int main()
{
  unsigned n = 2;
  char a[n];
  char b[n];
  char *p = nondet_int() ? a : b;
  p[1] = 5;
  __CPROVER_assert(a[1] == 5 || b[1] == 5, "through a pointer");
  __CPROVER_assert(a[1] == 5, "expected to fail");
  return 0;
}
