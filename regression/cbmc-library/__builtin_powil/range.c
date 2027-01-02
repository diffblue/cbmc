#include <assert.h>
#include <float.h>
#include <limits.h>
#include <math.h>

long double __builtin_powil(long double, int);

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  long double four = __builtin_powil(-2.0l, 2);
  assert(four > 3.999l && four < 4.345l);
  long double minus_eight = __builtin_powil(-2.0l, 3);
  assert(minus_eight < -7.99l && minus_eight > -10.1l);
  long double minus_eighth = __builtin_powil(-2.0l, -3);
  assert(minus_eighth < -0.08l && minus_eighth > -0.13l);
  // so do the special cases of -0 and -inf, where -INT_MIN would overflow
  assert(__builtin_powil(-HUGE_VALL, 3) == -HUGE_VALL);
  long double minus_zero = __builtin_powil(-0.0l, 3);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(__builtin_powil(-0.0l, -3) == -HUGE_VALL);
  minus_zero = __builtin_powil(-HUGE_VALL, -3);
  assert(minus_zero == 0 && signbit(minus_zero));
  long double zero = __builtin_powil(-HUGE_VALL, INT_MIN);
  assert(zero == 0 && !signbit(zero));
#if LDBL_MAX_EXP > DBL_MAX_EXP
  // 15 exponent bits
  long double small = 0x1p-10000l;
  long double big = 0x1p10000l;
  long double above_inf_x = 1.5l + 0x1p-16l;
  int above_inf_y = 32768;
  int tiny_y = -16384;
  long double least_normal = 0x1p-16382l;
#else
  // long double is double, as with Visual Studio or on Apple's Arm platforms
  long double small = 1e-200l;
  long double big = 1e200l;
  long double above_inf_x = 1.5l + 0x1p-20l;
  int above_inf_y = 2048;
  int tiny_y = -1024;
  long double least_normal = 0x1p-1022l;
#endif
  // beyond the range of the format, the result underflows or overflows
  assert(__builtin_powil(small, 2) == 0);
  minus_zero = __builtin_powil(-small, 3);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(__builtin_powil(big, 2) == HUGE_VALL);
  assert(__builtin_powil(-big, 3) == -HUGE_VALL);
  // the approximated word can exceed that of +inf, which overflows
  assert(__builtin_powil(above_inf_x, above_inf_y) == HUGE_VALL);
  // near the least normal number, a subnormal or zero result
  long double tiny = __builtin_powil(2.0l, tiny_y);
  assert(tiny >= 0 && tiny <= least_normal);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
