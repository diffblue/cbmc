#include <assert.h>
#include <errno.h>
#include <float.h>
#include <math.h>

int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  long double four = powl(-2.0l, 2.0l);
  assert(four > 3.999l && four < 4.345l);
  long double minus_eight = powl(-2.0l, 3.0l);
  assert(minus_eight < -7.99l && minus_eight > -10.1l);
  long double minus_eighth = powl(-2.0l, -3.0l);
  assert(minus_eighth < -0.08l && minus_eighth > -0.13l);
  // so do the special cases of -0 and -inf
  assert(powl(-HUGE_VALL, 3.0l) == -HUGE_VALL);
  long double minus_zero = powl(-0.0l, 3.0l);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(powl(-0.0l, -3.0l) == -HUGE_VALL);
  minus_zero = powl(-HUGE_VALL, -3.0l);
  assert(minus_zero == 0 && signbit(minus_zero));
#if LDBL_MAX_EXP > DBL_MAX_EXP
  // 15 exponent bits
  long double small = 0x1p-10000l;
  long double big = 0x1p10000l;
  long double huge_y = 0x1p16370l;
  long double above_inf_x = 1.5l + 0x1p-16l;
  long double above_inf_y = 32768.0l;
  long double tiny_y = -16383.5l;
  long double least_normal = 0x1p-16382l;
#else
  // long double is double, as with Visual Studio or on Apple's Arm platforms
  long double small = 1e-200l;
  long double big = 1e200l;
  long double huge_y = 1e308l;
  long double above_inf_x = 1.5l + 0x1p-20l;
  long double above_inf_y = 2048.0l;
  long double tiny_y = -1023.5l;
  long double least_normal = 0x1p-1022l;
#endif
  // beyond the range of the format, the result underflows or overflows
  assert(powl(small, 2.0l) == 0);
  minus_zero = powl(-small, 3.0l);
  assert(minus_zero == 0 && signbit(minus_zero));
  assert(powl(big, 2.0l) == HUGE_VALL);
  assert(powl(-big, 3.0l) == -HUGE_VALL);
  assert(powl(2.0l, huge_y) == HUGE_VALL);
  // the approximated word can exceed that of +inf, which overflows
  errno = 0;
  assert(powl(above_inf_x, above_inf_y) == HUGE_VALL);
  assert(errno == ERANGE);
  // near the least normal number, a subnormal or zero result
  long double tiny = powl(2.0l, tiny_y);
  assert(tiny >= 0 && tiny <= least_normal);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
