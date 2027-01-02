#include <assert.h>
#include <errno.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  double four = pow(-2.0, 2.0);
  assert(four > 3.999 && four < 4.345);
  double minus_eight = pow(-2.0, 3.0);
  assert(minus_eight < -7.99 && minus_eight > -10.1);
  double minus_eighth = pow(-2.0, -3.0);
  assert(minus_eighth < -0.08 && minus_eighth > -0.13);
  // so do the special cases of -0 and -inf
  assert(pow(-HUGE_VAL, 3.0) == -HUGE_VAL);
  double minus_zero = pow(-0.0, 3.0);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(pow(-0.0, -3.0) == -HUGE_VAL);
  minus_zero = pow(-HUGE_VAL, -3.0);
  assert(minus_zero == 0 && signbit(minus_zero));
  // beyond the range of the format, the result underflows or overflows
  double small = 1e-200;
  assert(pow(small, 2.0) == 0);
  minus_zero = pow(-small, 3.0);
  assert(minus_zero == 0 && signbit(minus_zero));
  double big = 1e200;
  assert(pow(big, 2.0) == HUGE_VAL);
  assert(pow(-big, 3.0) == -HUGE_VAL);
  assert(pow(2.0, 1e308) == HUGE_VAL);
  // the approximated word can exceed that of +inf, which overflows
  errno = 0;
  assert(pow(1.5 + 0x1p-20, 2048.0) == HUGE_VAL);
  assert(errno == ERANGE);
  // near the least normal number, a subnormal or zero result
  double tiny = pow(2.0, -1023.5);
  assert(tiny >= 0 && tiny <= 0x1p-1022);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
