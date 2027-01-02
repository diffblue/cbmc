#ifdef _WIN32
#  define _USE_MATH_DEFINES
#endif
#include <assert.h>
#include <math.h>

int main()
{
  // just above the threshold of underflow, a subnormal or zero result
  float tiny = expf(-88.5f);
  assert(tiny >= 0 && tiny <= 0x1p-126f);
  // at the threshold of overflow, a number, possibly infinite
  float huge = expf(128.0f * (float)M_LN2);
  assert(huge == huge && huge > 1);
  // a subnormal result need not be zero, so this assertion fails
  assert(tiny == 0);
  return 0;
}
