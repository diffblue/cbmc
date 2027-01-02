#include <assert.h>
#include <limits.h>
#include <math.h>

double __builtin_powi(double, int);

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  double four = __builtin_powi(-2.0, 2);
  assert(four > 3.999 && four < 4.345);
  double minus_eight = __builtin_powi(-2.0, 3);
  assert(minus_eight < -7.99 && minus_eight > -10.1);
  double minus_eighth = __builtin_powi(-2.0, -3);
  assert(minus_eighth < -0.08 && minus_eighth > -0.13);
  // so do the special cases of -0 and -inf, where -INT_MIN would overflow
  assert(__builtin_powi(-HUGE_VAL, 3) == -HUGE_VAL);
  double minus_zero = __builtin_powi(-0.0, 3);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(__builtin_powi(-0.0, -3) == -HUGE_VAL);
  minus_zero = __builtin_powi(-HUGE_VAL, -3);
  assert(minus_zero == 0 && signbit(minus_zero));
  double zero = __builtin_powi(-HUGE_VAL, INT_MIN);
  assert(zero == 0 && !signbit(zero));
  // beyond the range of the format, the result underflows or overflows
  double small = 1e-200;
  assert(__builtin_powi(small, 2) == 0);
  minus_zero = __builtin_powi(-small, 3);
  assert(minus_zero == 0 && signbit(minus_zero));
  double big = 1e200;
  assert(__builtin_powi(big, 2) == HUGE_VAL);
  assert(__builtin_powi(-big, 3) == -HUGE_VAL);
  // the approximated word can exceed that of +inf, which overflows
  assert(__builtin_powi(1.5 + 0x1p-20, 2048) == HUGE_VAL);
  // near the least normal number, a subnormal or zero result
  double tiny = __builtin_powi(2.0, -1024);
  assert(tiny >= 0 && tiny <= 0x1p-1022);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
