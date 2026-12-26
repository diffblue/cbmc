#include <assert.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  float four = powf(-2.0f, 2.0f);
  assert(four > 3.999f && four < 4.345f);
  float minus_eight = powf(-2.0f, 3.0f);
  assert(minus_eight < -7.99f && minus_eight > -10.1f);
  // beyond the range of the format, the result underflows or overflows
  float small = 1e-30f;
  assert(powf(small, 2.0f) == 0);
  float minus_zero = powf(-small, 3.0f);
  assert(minus_zero == 0 && 1 / minus_zero == -HUGE_VALF);
  float big = 1e30f;
  assert(powf(big, 2.0f) == HUGE_VALF);
  assert(powf(-big, 3.0f) == -HUGE_VALF);
  // near the least normal number, the result is not negative or NaN
  float tiny = powf(2.0f, -126.5f);
  assert(tiny >= 0 && tiny < 0x1p-124f);
  return 0;
}
