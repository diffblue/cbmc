#include <assert.h>
#include <math.h>

double __builtin_powi(double, int);

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  double four = __builtin_powi(-2.0, 2);
  assert(four > 3.999 && four < 4.345);
  double minus_eight = __builtin_powi(-2.0, 3);
  assert(minus_eight < -7.99 && minus_eight > -10.1);
  // beyond the range of the format, the result underflows or overflows
  double small = 1e-200;
  assert(__builtin_powi(small, 2) == 0);
  double minus_zero = __builtin_powi(-small, 3);
  assert(minus_zero == 0 && 1 / minus_zero == -HUGE_VAL);
  double big = 1e200;
  assert(__builtin_powi(big, 2) == HUGE_VAL);
  assert(__builtin_powi(-big, 3) == -HUGE_VAL);
  // near the least normal number, the result is not negative or NaN
  double tiny = __builtin_powi(0.5, 1023);
  assert(tiny >= 0 && tiny < 1);
  return 0;
}
