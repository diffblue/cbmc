#include <assert.h>
#include <float.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  long double four = powl(-2.0l, 2.0l);
  assert(four > 3.999l && four < 4.345l);
  long double minus_eight = powl(-2.0l, 3.0l);
  assert(minus_eight < -7.99l && minus_eight > -10.1l);
#if LDBL_MAX_EXP > DBL_MAX_EXP
  // 15 exponent bits
  long double small = 0x1p-10000l;
  long double big = 0x1p10000l;
  long double tiny = powl(2.0l, -16382.5l);
  long double tiny_bound = 0x1p-16380l;
#else
  // long double is double, as with Visual Studio or on Apple's Arm platforms
  long double small = 1e-200l;
  long double big = 1e200l;
  long double tiny = powl(2.0l, -1023.5l);
  long double tiny_bound = 0x1p-1020l;
#endif
  // beyond the range of the format, the result underflows or overflows
  assert(powl(small, 2.0l) == 0);
  long double minus_zero = powl(-small, 3.0l);
  assert(minus_zero == 0 && 1 / minus_zero == -HUGE_VALL);
  assert(powl(big, 2.0l) == HUGE_VALL);
  assert(powl(-big, 3.0l) == -HUGE_VALL);
  // near the least normal number, the result is not negative or NaN
  assert(tiny >= 0 && tiny < tiny_bound);
  return 0;
}
