#include <assert.h>

__CPROVER_Float128 truncf128(__CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  // 2 - 2^-100 rounds to 2 in the x87 extended format
  __CPROVER_Float128 y = 2 - (__CPROVER_Float128)0x1p-100;
  assert(truncf128(y) == 1);
  assert(truncf128(-y) == -1);
  assert(truncf128(x) == 1);
  assert(__CPROVER_signf128(truncf128(-(__CPROVER_Float128)0.5)));
  return 0;
}
