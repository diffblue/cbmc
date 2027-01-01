// Arithmetic on unconstrained (non-NaN) operands. Each descriptor checks a
// subset of the properties, as the solvers take much longer for all of them
// together.
float nondet_float(void);
double nondet_double(void);

int main()
{
  float f = nondet_float();
  __CPROVER_assume(f == f);
  float sum = f + 1.0f;
  __CPROVER_assert(sum != 0.0f, "sum can be zero");
  __CPROVER_assert(sum == sum, "sum is not NaN");
  float difference = f - 1.0f;
  __CPROVER_assert(difference != 0.0f, "difference can be zero");
  float product = f * 2.0f;
  __CPROVER_assert(product != 1.0f, "product can be one");
  float quotient = f / 3.0f;
  __CPROVER_assert(quotient != 1.0f, "quotient can be one");

  double d = nondet_double();
  __CPROVER_assume(d == d);
  double double_sum = d + 1.0;
  __CPROVER_assert(double_sum != 0.0, "double sum can be zero");
  return 0;
}
