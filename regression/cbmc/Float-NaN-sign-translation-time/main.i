// The sign of NaN results of evaluations during translation, which the
// compiler computes, and of the same operations at execution time, which
// the architecture computes. This file is preprocessed (.i) so that the
// --os option of each test selects the compiler flavour on any host.

// Objects with static storage duration, initialized during translation.
// 1e308 * 10.0 is an infinity, as C has no infinity constant without a
// header.
static double s_div_zero = 0.0 / 0.0;
static double s_div_neg_zero = 0.0 / -0.0;
static double s_inf_minus_inf = (1e308 * 10.0) - (1e308 * 10.0);
static double s_neg_inf_times_zero = -(1e308 * 10.0) * 0.0;
static double s_neg_inf_div_inf = -(1e308 * 10.0) / (1e308 * 10.0);
// a NaN operand: -(0.0 / 0.0), which is negative with GCC and Clang
static double s_one_minus_nan = 1.0 - -(0.0 / 0.0);
static double s_nan_times_minus_two = -(0.0 / 0.0) * -2.0;
static float s_nan_to_float = (float)-(0.0 / 0.0);

int main(void)
{
  // a static object in a function is initialized during translation, too
  static double s_local_div_neg_zero = 0.0 / -0.0;

  // the same operations at execution time
  double zero, inf, nan;
  __CPROVER_assume(zero == 0.0 && !__CPROVER_signd(zero));
  __CPROVER_assume(__CPROVER_isinfd(inf) && !__CPROVER_signd(inf));
  __CPROVER_assume(__CPROVER_isnand(nan) && __CPROVER_signd(nan));
  double r_div_zero = zero / zero;
  double r_div_neg_zero = zero / -zero;
  double r_inf_minus_inf = inf - inf;
  double r_neg_inf_times_zero = -inf * zero;
  double r_one_minus_nan = 1.0 - nan;
  float r_nan_to_float = (float)nan;
  // An array size that depends on floating-point arithmetic is not an
  // integer constant expression, so that the array has variable length,
  // and its size is evaluated at execution time.
  char vla[__CPROVER_signd(0.0 / -0.0) + 1];

  __CPROVER_assert(
    __CPROVER_isnand(s_div_zero) && __CPROVER_isnand(s_div_neg_zero) &&
      __CPROVER_isnand(s_inf_minus_inf) &&
      __CPROVER_isnand(s_neg_inf_times_zero) &&
      __CPROVER_isnand(s_neg_inf_div_inf) &&
      __CPROVER_isnand(s_one_minus_nan) &&
      __CPROVER_isnand(s_nan_times_minus_two) &&
      __CPROVER_isnanf(s_nan_to_float) &&
      __CPROVER_isnand(s_local_div_neg_zero),
    "the static objects are NaNs");

  __CPROVER_assert(__CPROVER_signd(s_div_zero), "static 0/0 is negative");
  __CPROVER_assert(__CPROVER_signd(s_div_neg_zero), "static 0/-0 is negative");
  __CPROVER_assert(
    __CPROVER_signd(s_inf_minus_inf), "static inf-inf is negative");
  __CPROVER_assert(
    __CPROVER_signd(s_neg_inf_times_zero), "static -inf times 0 is negative");
  __CPROVER_assert(
    __CPROVER_signd(s_neg_inf_div_inf), "static -inf/inf is negative");
  __CPROVER_assert(
    __CPROVER_signd(s_one_minus_nan), "static 1-NaN is negative");
  __CPROVER_assert(
    __CPROVER_signd(s_nan_times_minus_two), "static NaN times -2 is negative");
  __CPROVER_assert(
    __CPROVER_signf(s_nan_to_float), "static (float)NaN is negative");
  __CPROVER_assert(
    __CPROVER_signd(s_local_div_neg_zero), "static local 0/-0 is negative");

  __CPROVER_assert(__CPROVER_signd(r_div_zero), "0/0 is negative");
  __CPROVER_assert(!__CPROVER_signd(r_div_zero), "0/0 is positive");
  __CPROVER_assert(__CPROVER_signd(r_div_neg_zero), "0/-0 is negative");
  __CPROVER_assert(!__CPROVER_signd(r_div_neg_zero), "0/-0 is positive");
  __CPROVER_assert(__CPROVER_signd(r_inf_minus_inf), "inf-inf is negative");
  __CPROVER_assert(
    __CPROVER_signd(r_neg_inf_times_zero), "-inf times 0 is negative");
  __CPROVER_assert(__CPROVER_signd(r_one_minus_nan), "1-NaN is negative");
  __CPROVER_assert(!__CPROVER_signd(r_one_minus_nan), "1-NaN is positive");
  __CPROVER_assert(__CPROVER_signf(r_nan_to_float), "(float)NaN is negative");
  __CPROVER_assert(sizeof(vla) == 2, "array size 0/-0 is negative");
  __CPROVER_assert(sizeof(vla) == 1, "array size 0/-0 is positive");
  return 0;
}
