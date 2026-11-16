float nondet_float(void);

int main()
{
  // Rounding modes of different integer types: the SMT2 back-end must not
  // produce ill-typed function definitions.
  float x = nondet_float();
  __CPROVER_assume(x == 4.0f);
  float y = nondet_float();
  __CPROVER_assume(y == 9.0f);
  __CPROVER_assert(__CPROVER_sqrtf(x, (long)0) == 2.0f, "long rounding mode");
  __CPROVER_assert(__CPROVER_sqrtf(y, (char)0) == 3.0f, "char rounding mode");

  // Arguments are converted to the parameter type.
  __CPROVER_assert(__CPROVER_sqrtd(4, 0) == 2.0, "integer argument");
  __CPROVER_assert(
    __CPROVER_sqrtf(2.0, 0) == 0x1.6a09e6p+0f, "double argument of sqrtf");

  return 0;
}
