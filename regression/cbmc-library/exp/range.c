#ifdef _WIN32
#  define _USE_MATH_DEFINES
#endif
#include <assert.h>
#include <math.h>

int main()
{
  // just above the threshold of underflow, a subnormal or zero result
  double tiny = exp(-709.5);
  assert(tiny >= 0 && tiny <= 0x1p-1022);
  // at the threshold of overflow, a number, possibly infinite
  double huge = exp(1024.0 * M_LN2);
  assert(huge == huge && huge > 1);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
