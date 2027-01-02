int nondet_int();

int main()
{
  unsigned n = 2;
  int m[n][2];
  int *q = nondet_int() ? &m[0][1] : &m[1][0];
  *q = 7;
  __CPROVER_assert(m[0][1] == 7 || m[1][0] == 7, "through a pointer");
  __CPROVER_assert(m[0][1] == 7, "expected to fail");
  return 0;
}
