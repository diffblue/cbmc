#include <assert.h>
#ifdef _WIN32
#  define _USE_MATH_DEFINES
#endif
#include <math.h>

__CPROVER_Float128 logf128(__CPROVER_Float128);

int main(void)
{
  // the largest binary128 value, (2 - 2^-112) * 2^16383, which rounds to
  // infinity in the x87 extended format, the long double of x86
  __CPROVER_Float128 p = (__CPROVER_Float128)0x1p1000;
  p = p * p * p * p; // 2^4000
  p = p * p * p * p; // 2^16000
  __CPROVER_Float128 max =
    (2 - (__CPROVER_Float128)0x1p-112) * p * (__CPROVER_Float128)0x1p383;

  __CPROVER_Float128 one = logf128(M_E);
  assert(one > 0.942 && one < 1.002);
  assert(logf128(1) == 0);
  assert(logf128(0) == -__CPROVER_inff128());
  // logf128(max) is about 16384 * ln(2) = 11356.52...
  __CPROVER_Float128 l = logf128(max);
  assert(l > 11356 && l < 11357);
  return 0;
}
