#include <assert.h>
#ifdef _WIN32
#  define _USE_MATH_DEFINES
#endif
#include <math.h>

__CPROVER_Float128 expf128(__CPROVER_Float128);
int main()
{
  // just above the threshold of underflow, a subnormal or zero result
  __CPROVER_Float128 tiny = expf128(-11356);
  assert(tiny >= 0 && tiny < 1);
  // at the threshold of overflow, a number, possibly infinite
  __CPROVER_Float128 huge = expf128(16384 * (__CPROVER_Float128)M_LN2);
  assert(huge == huge && huge > 1);
  return 0;
}
