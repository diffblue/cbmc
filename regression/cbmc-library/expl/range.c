#ifdef _WIN32
#  define _USE_MATH_DEFINES
#endif
#include <assert.h>
#include <float.h>
#include <math.h>

int main()
{
#if LDBL_MAX_EXP > DBL_MAX_EXP
  // 15 exponent bits
  long double tiny = expl(-11356.0l);
  long double tiny_bound = 0x1p-16380l;
  long double huge = expl(16384.0l * M_LN2);
#else
  // long double is double, as with Visual Studio or on Apple's Arm platforms
  long double tiny = expl(-709.5l);
  long double tiny_bound = 0x1p-1020l;
  long double huge = expl(1024.0l * M_LN2);
#endif
  // just above the threshold of underflow, a subnormal or zero result
  assert(tiny >= 0 && tiny < tiny_bound);
  // at the threshold of overflow, a number, possibly infinite
  assert(huge == huge && huge > 1);
  return 0;
}
