#include <assert.h>

__CPROVER_Float128 log2f128(__CPROVER_Float128);

int main(void)
{
  // the largest binary128 value, (2 - 2^-112) * 2^16383, which rounds to
  // infinity in the x87 extended format, the long double of x86
  __CPROVER_Float128 p = (__CPROVER_Float128)0x1p1000;
  p = p * p * p * p; // 2^4000
  p = p * p * p * p; // 2^16000
  __CPROVER_Float128 max =
    (2 - (__CPROVER_Float128)0x1p-112) * p * (__CPROVER_Float128)0x1p383;

  __CPROVER_Float128 one = log2f128(2);
  assert(one > 0.999 && one < 1.087);
  assert(log2f128(1) == 0);
  assert(log2f128(0) == -__CPROVER_inff128());
  // log2f128(max) is about 16384
  __CPROVER_Float128 l = log2f128(max);
  assert(l > 16383 && l < 16385);
  return 0;
}
