typedef __CPROVER_floatbv[16][2] ft;
ft nondet_ft(void);

int main(void)
{
  ft a = nondet_ft(), b = nondet_ft();
  __CPROVER_assume(a == (ft)2.0f && b == (ft)4.0f);
  __CPROVER_assert(a + b == (ft)6.0f, "addition");
  __CPROVER_assert(a * b == (ft)8.0f, "multiplication");
  __CPROVER_assert(a / b == (ft)0.5f, "division");
  __CPROVER_assert(a / b == (ft)0.25f, "expected to fail");
  return 0;
}
