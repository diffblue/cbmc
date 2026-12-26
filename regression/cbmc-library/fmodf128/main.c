#include <assert.h>

__CPROVER_Float128 fmodf128(__CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  // fmodf128 uses __CPROVER_fmodf128, which approximates the result as
  // x - (x / y) * y (see main2.c); test only what that gets right
  assert(fmodf128(x, __CPROVER_inff128()) == x);
  assert(fmodf128(-x, __CPROVER_inff128()) == -x);
  assert(fmodf128(4 * x, x) == 0);
  return 0;
}
