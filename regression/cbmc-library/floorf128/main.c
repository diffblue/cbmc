#include <assert.h>

__CPROVER_Float128 floorf128(__CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);
  __CPROVER_Float128 p100 = (__CPROVER_Float128)0x1p100;

  assert(floorf128(x) == 1);
  assert(floorf128(-x) == -2);
  // -(2^100 + 0.5) rounds to -2^100 in the x87 extended format
  assert(floorf128(-(p100 + (__CPROVER_Float128)0.5)) == -(p100 + 1));
  assert(__CPROVER_signf128(floorf128(-(__CPROVER_Float128)0.0)));
  return 0;
}
