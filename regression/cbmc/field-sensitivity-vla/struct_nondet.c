unsigned nondet_unsigned();

int main()
{
  unsigned n = nondet_unsigned();
  __CPROVER_assume(n > 0 && n < 4);

  // a variable-length array as a struct member is a GNU C extension
  struct
  {
    int x;
    float f[n];
  } s, t;
  s.x = 1;
  s.f[0] = 1.0f;
  t = s;
  __CPROVER_assert(t.x == 1 && t.f[0] == 1.0f, "struct copy");

  __CPROVER_assert(t.f[0] == 2.0f, "expected to fail");

  return 0;
}
