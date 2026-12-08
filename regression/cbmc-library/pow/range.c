#include <assert.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  double four = pow(-2.0, 2.0);
  assert(four > 3.999 && four < 4.345);
  double minus_eight = pow(-2.0, 3.0);
  assert(minus_eight < -7.99 && minus_eight > -10.1);
  // beyond the range of the format, the result underflows or overflows
  double small = 1e-200;
  assert(pow(small, 2.0) == 0);
  double minus_zero = pow(-small, 3.0);
  assert(minus_zero == 0 && 1 / minus_zero == -HUGE_VAL);
  double big = 1e200;
  assert(pow(big, 2.0) == HUGE_VAL);
  assert(pow(-big, 3.0) == -HUGE_VAL);
  // near the least normal number, the result is not negative or NaN
  double tiny = pow(2.0, -1023.5);
  assert(tiny >= 0 && tiny < 0x1p-1020);
  return 0;
}
