#include <assert.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  long double four = powl(-2.0l, 2.0l);
  assert(four > 3.999l && four < 4.345l);
  long double minus_eight = powl(-2.0l, 3.0l);
  assert(minus_eight < -7.99l && minus_eight > -10.1l);
  // beyond the range of the format, the result underflows or overflows
  long double small = 0x1p-10000l;
  assert(powl(small, 2.0l) == 0);
  long double big = 0x1p10000l;
  assert(powl(big, 2.0l) == HUGE_VALL);
  assert(powl(-big, 3.0l) == -HUGE_VALL);
  // near the least normal number, the result is not negative or NaN
  long double tiny = powl(2.0l, -16382.5l);
  assert(tiny >= 0 && tiny < 0x1p-16380l);
  return 0;
}
