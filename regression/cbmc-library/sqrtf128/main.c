#include <assert.h>

__CPROVER_Float128 sqrtf128(__CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  // x * x is 1 + 2^-99 + 2^-200, rounded to 1 + 2^-99, and its square root,
  // 1 + 2^-100 - 2^-201 + ..., rounds to x
  __CPROVER_Float128 x2 = x * x;
  assert(x2 == 1 + (__CPROVER_Float128)0x1p-99);
  assert(sqrtf128(x2) == x);
  return 0;
}
