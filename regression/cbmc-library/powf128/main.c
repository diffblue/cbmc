#include <assert.h>

__CPROVER_Float128 powf128(__CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  __CPROVER_Float128 four = powf128(2, 2);
  assert(four > 3.999 && four < 4.345);
  assert(powf128(x, 0) == 1);
  assert(powf128(1, x) == 1);
  // x is not 1, so that x to the power of infinity is infinity
  assert(powf128(x, __CPROVER_inff128()) == __CPROVER_inff128());
  return 0;
}
