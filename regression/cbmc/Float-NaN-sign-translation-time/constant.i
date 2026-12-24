// The sign of NaN results in constant expressions, which the compiler
// evaluates during translation. GCC rejects these expressions as not
// constant, as it does not fold invalid operations outside initializers
// (unless -fno-trapping-math is given); Clang accepts them. This file is
// preprocessed (.i) so that the --os option of each test selects the
// compiler flavour on any host.

enum
{
  E_div_neg_zero = __builtin_signbit(0.0 / -0.0),
  E_neg_inf_times_zero = __builtin_signbit(-(1e308 * 10.0) * 0.0),
  E_one_minus_nan = __builtin_signbit(1.0 - -(0.0 / 0.0))
};

_Static_assert(__builtin_isnan(0.0 / 0.0), "0.0 / 0.0 is a NaN");

int main(void)
{
  __CPROVER_assert(E_div_neg_zero, "enumerator 0/-0 is negative");
  __CPROVER_assert(E_neg_inf_times_zero, "enumerator -inf times 0 is negative");
  __CPROVER_assert(E_one_minus_nan, "enumerator 1-NaN is negative");

  int negative;
  switch(1)
  {
  case __builtin_signbit(0.0 / -0.0):
    negative = 1;
    break;
  default:
    negative = 0;
  }
  __CPROVER_assert(negative, "case label 0/-0 is negative");

  __CPROVER_assert(
    __builtin_constant_p(0.0 / -0.0), "__builtin_constant_p of 0/-0 is 1");
  return 0;
}
