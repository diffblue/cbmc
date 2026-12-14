int main()
{
  // The conversions in the operands of __CPROVER_remainderf need a rounding
  // mode, which adjust_float_expressions has to bind: the propositional
  // back end ignores a conversion between floating-point types without one,
  // which leaves its result unconstrained.
  double x;
  __CPROVER_assume(x == 1.5);
  float r = __CPROVER_remainderf((float)x, 1.0f);
  __CPROVER_assert(r == r, "the remainder of 1.5 and 1 is not NaN");
  float n = __CPROVER_remainderf((float)x, 0.0f);
  __CPROVER_assert(n != n, "the remainder of 1.5 and 0 is NaN");
  return 0;
}
