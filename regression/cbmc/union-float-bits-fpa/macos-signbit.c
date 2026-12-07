// signbit as the macOS SDK's <math.h> implements it (__inline_signbitf and
// __inline_signbitd), so that the bits of a float are read through a union
// on every platform.

static int inline_signbitf(float x)
{
  union
  {
    float f;
    unsigned int u;
  } u;
  u.f = x;
  return (int)(u.u >> 31);
}

static int inline_signbitd(double x)
{
  union
  {
    double f;
    unsigned long long u;
  } u;
  u.f = x;
  return (int)(u.u >> 63);
}

int main(void)
{
  float f;
  double d;
  // NaN has no sign in the SMT-LIB FPA theory
  __CPROVER_assume(!__CPROVER_isnanf(f) && !__CPROVER_isnand(d));

  __CPROVER_assert(inline_signbitf(f) == __CPROVER_signf(f), "float");
  __CPROVER_assert(inline_signbitd(d) == __CPROVER_signd(d), "double");

  return 0;
}
