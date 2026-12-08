#include <assert.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  float four = __builtin_powif(-2.0f, 2);
  assert(four > 3.999f && four < 4.345f);
  float minus_eight = __builtin_powif(-2.0f, 3);
  assert(minus_eight < -7.99f && minus_eight > -10.1f);
  // beyond the range of the format, the result underflows or overflows
  float small = 1e-30f;
  assert(__builtin_powif(small, 2) == 0);
  float big = 1e30f;
  assert(__builtin_powif(big, 2) == HUGE_VALF);
  assert(__builtin_powif(-big, 3) == -HUGE_VALF);
  // near the least normal number, the result is not negative or NaN
  float tiny = __builtin_powif(0.5f, 126);
  assert(tiny >= 0 && tiny < 1);
  return 0;
}
