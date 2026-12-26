#include <assert.h>

__CPROVER_Float128 modff128(__CPROVER_Float128, __CPROVER_Float128 *);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);
  __CPROVER_Float128 p100 = (__CPROVER_Float128)0x1p100;

  __CPROVER_Float128 i;
  assert(modff128(x, &i) == (__CPROVER_Float128)0x1p-100 && i == 1);
  assert(modff128(-x, &i) == -(__CPROVER_Float128)0x1p-100 && i == -1);
  // 2^100 + 0.5 rounds to 2^100 in the x87 extended format
  assert(modff128(p100 + (__CPROVER_Float128)0.5, &i) == 0.5 && i == p100);
  return 0;
}
