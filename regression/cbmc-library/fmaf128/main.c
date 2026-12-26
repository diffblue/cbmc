#include <assert.h>

__CPROVER_Float128
  fmaf128(__CPROVER_Float128, __CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  // x * x - 1 is 2^-99 + 2^-200, which only the fused operation keeps
  __CPROVER_Float128 r = fmaf128(x, x, -1);
  assert(r == (__CPROVER_Float128)0x1p-99 + (__CPROVER_Float128)0x1p-200);
  assert(r != x * x - 1);
  assert(fmaf128(1, 2, 3) == 5);
  return 0;
}
