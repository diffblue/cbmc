struct S
{
  int a, b, c, d, e, f;
} s;

void h_contract(void) __CPROVER_assigns(s.a, s.b, s.c, s.d, s.e, s.f);

typedef void (*fp_t)(void);

void foo(fp_t fp)
  // clang-format off
  __CPROVER_requires(__CPROVER_obeys_contract(fp, h_contract))
  __CPROVER_assigns(s)
// clang-format on
{
CALL:
  fp();
}

int main()
{
  fp_t fp;
  foo(fp);
  return 0;
}
