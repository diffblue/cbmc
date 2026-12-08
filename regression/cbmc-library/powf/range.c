#include <assert.h>
#include <errno.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  float four = powf(-2.0f, 2.0f);
  assert(four > 3.999f && four < 4.345f);
  float minus_eight = powf(-2.0f, 3.0f);
  assert(minus_eight < -7.99f && minus_eight > -10.1f);
  float minus_eighth = powf(-2.0f, -3.0f);
  assert(minus_eighth < -0.08f && minus_eighth > -0.13f);
  // so do the special cases of -0 and -inf
  assert(powf(-HUGE_VALF, 3.0f) == -HUGE_VALF);
  float minus_zero = powf(-0.0f, 3.0f);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(powf(-0.0f, -3.0f) == -HUGE_VALF);
  minus_zero = powf(-HUGE_VALF, -3.0f);
  assert(minus_zero == 0 && signbit(minus_zero));
  // beyond the range of the format, the result underflows or overflows
  float small = 1e-30f;
  assert(powf(small, 2.0f) == 0);
  minus_zero = powf(-small, 3.0f);
  assert(minus_zero == 0 && signbit(minus_zero));
  float big = 1e30f;
  assert(powf(big, 2.0f) == HUGE_VALF);
  assert(powf(-big, 3.0f) == -HUGE_VALF);
  assert(powf(2.0f, 1e38f) == HUGE_VALF);
  // the approximated word can exceed that of +inf, which overflows
  errno = 0;
  assert(powf(1.5f + 0x1p-23f, 256.0f) == HUGE_VALF);
  assert(errno == ERANGE);
  // near the least normal number, a subnormal or zero result
  float tiny = powf(2.0f, -127.5f);
  assert(tiny >= 0 && tiny <= 0x1p-126f);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
