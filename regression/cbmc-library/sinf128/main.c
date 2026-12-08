#include <assert.h>

__CPROVER_Float128 sinf128(__CPROVER_Float128);

int main(void)
{
  // the largest binary128 value, (2 - 2^-112) * 2^16383, which rounds to
  // infinity in the x87 extended format, the long double of x86
  __CPROVER_Float128 p = (__CPROVER_Float128)0x1p1000;
  p = p * p * p * p; // 2^4000
  p = p * p * p * p; // 2^16000
  __CPROVER_Float128 max =
    (2 - (__CPROVER_Float128)0x1p-112) * p * (__CPROVER_Float128)0x1p383;

  __CPROVER_Float128 s = sinf128(max);
  assert(s >= -1 && s <= 1);
  assert(sinf128(0) == 0);
  assert(__CPROVER_isnanf128(sinf128(__CPROVER_inff128())));
  return 0;
}
