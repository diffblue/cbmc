#include <assert.h>
#include <fenv.h>

__CPROVER_Float128 nearbyintf128(__CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);
  __CPROVER_Float128 p100 = (__CPROVER_Float128)0x1p100;

  // 2^100 + 1.5 rounds to 2^100 in the x87 extended format
  __CPROVER_Float128 y = p100 + (__CPROVER_Float128)1.5;
  // the tie rounds to the even 2^100 + 2
  assert(nearbyintf128(y) == p100 + 2);
  assert(nearbyintf128(x) == 1);
  fesetround(FE_UPWARD);
  assert(nearbyintf128(x) == 2);
  fesetround(FE_DOWNWARD);
  assert(nearbyintf128(-x) == -2);
  fesetround(FE_TOWARDZERO);
  assert(nearbyintf128(y) == p100 + 1);
  return 0;
}
