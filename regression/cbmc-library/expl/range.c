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
  long double least_normal = 0x1p-16382l;
  long double huge = expl(16384.0l * M_LN2);
#else
  // long double is double, as with Visual Studio or on Apple's Arm platforms
  long double tiny = expl(-709.5l);
  long double least_normal = 0x1p-1022l;
  long double huge = expl(1024.0l * M_LN2);
#endif
  // just above the threshold of underflow, a subnormal or zero result
  assert(tiny >= 0 && tiny <= least_normal);
  // at the threshold of overflow, a number, possibly infinite
  assert(huge == huge && huge > 1);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
