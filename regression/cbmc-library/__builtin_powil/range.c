#include <assert.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  long double four = __builtin_powil(-2.0l, 2);
  assert(four > 3.999l && four < 4.345l);
  long double minus_eight = __builtin_powil(-2.0l, 3);
  assert(minus_eight < -7.99l && minus_eight > -10.1l);
  // beyond the range of the format, the result underflows or overflows
  long double small = 0x1p-10000l;
  assert(__builtin_powil(small, 2) == 0);
  long double big = 0x1p10000l;
  assert(__builtin_powil(big, 2) == HUGE_VALL);
  assert(__builtin_powil(-big, 3) == -HUGE_VALL);
  // near the least normal number, the result is not negative or NaN
  long double tiny = __builtin_powil(0.5l, 16382);
  assert(tiny >= 0 && tiny < 1);
  return 0;
}
