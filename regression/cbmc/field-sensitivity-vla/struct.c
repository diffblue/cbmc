int nondet_int();

int main()
{
  unsigned n = 2;

  // a variable-length array as a struct or union member is a GNU C extension
  struct S
  {
    int x;
    float f[n * 2];
  } s, t, *p;
  s.x = 1;
  s.f[0] = 1.0f;
  s.f[3] = 2.0f;
  t = s;
  __CPROVER_assert(t.x == 1 && t.f[3] == 2.0f, "struct copy");

  p = nondet_int() ? &s : &t;
  p->f[1] = 3.0f;
  __CPROVER_assert(s.f[1] == 3.0f || t.f[1] == 3.0f, "through a pointer");

  struct
  {
    int x;
    struct
    {
      float g[n];
    } in;
  } u, v;
  u.x = 1;
  u.in.g[1] = 4.0f;
  v = u;
  __CPROVER_assert(v.in.g[1] == 4.0f, "nested struct");

  union
  {
    int x;
    char c[n * 2];
  } w;
  w.c[0] = 5;
  __CPROVER_assert(w.c[0] == 5, "union");

  __CPROVER_assert(t.f[3] == 1.0f, "expected to fail");

  return 0;
}
