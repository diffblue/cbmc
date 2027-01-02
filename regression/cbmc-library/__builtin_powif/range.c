#include <assert.h>
#include <limits.h>
#include <math.h>

float __builtin_powif(float, int);

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  float four = __builtin_powif(-2.0f, 2);
  assert(four > 3.999f && four < 4.345f);
  float minus_eight = __builtin_powif(-2.0f, 3);
  assert(minus_eight < -7.99f && minus_eight > -10.1f);
  float minus_eighth = __builtin_powif(-2.0f, -3);
  assert(minus_eighth < -0.08f && minus_eighth > -0.13f);
  // so do the special cases of -0 and -inf, where -INT_MIN would overflow
  assert(__builtin_powif(-HUGE_VALF, 3) == -HUGE_VALF);
  float minus_zero = __builtin_powif(-0.0f, 3);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(__builtin_powif(-0.0f, -3) == -HUGE_VALF);
  minus_zero = __builtin_powif(-HUGE_VALF, -3);
  assert(minus_zero == 0 && signbit(minus_zero));
  float zero = __builtin_powif(-HUGE_VALF, INT_MIN);
  assert(zero == 0 && !signbit(zero));
  // beyond the range of the format, the result underflows or overflows
  float small = 1e-30f;
  assert(__builtin_powif(small, 2) == 0);
  minus_zero = __builtin_powif(-small, 3);
  assert(minus_zero == 0 && signbit(minus_zero));
  float big = 1e30f;
  assert(__builtin_powif(big, 2) == HUGE_VALF);
  assert(__builtin_powif(-big, 3) == -HUGE_VALF);
  // the approximated word can exceed that of +inf, which overflows
  assert(__builtin_powif(1.5f + 0x1p-23f, 256) == HUGE_VALF);
  // near the least normal number, a subnormal or zero result
  float tiny = __builtin_powif(2.0f, -128);
  assert(tiny >= 0 && tiny <= 0x1p-126f);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
