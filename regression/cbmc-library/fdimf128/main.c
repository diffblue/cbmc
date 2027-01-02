#include <assert.h>

__CPROVER_Float128 fdimf128(__CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  assert(fdimf128(x, 1) == (__CPROVER_Float128)0x1p-100);
  assert(fdimf128(1, x) == 0 && !__CPROVER_signf128(fdimf128(1, x)));
  assert(fdimf128(-x, -x) == 0 && !__CPROVER_signf128(fdimf128(-x, -x)));
  return 0;
}
