#include <assert.h>
#include <fenv.h>

long long int llrintf128(__CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  // 2.5 + 2^-100 rounds to 2.5 in the x87 extended format, a tie
  __CPROVER_Float128 y = (__CPROVER_Float128)2.5 + (__CPROVER_Float128)0x1p-100;
  assert(llrintf128(y) == 3LL);
  assert(llrintf128(-y) == -3LL);
  assert(llrintf128((__CPROVER_Float128)2.5) == 2LL);

  // 2^40 + 0.5 + 2^-60 rounds to 2^40 + 0.5 in the x87 extended format
  __CPROVER_Float128 z = (__CPROVER_Float128)0x1p40 + (__CPROVER_Float128)0.5 +
                         (__CPROVER_Float128)0x1p-60;
  assert(llrintf128(z) == (1LL << 40) + 1);

  fesetround(FE_UPWARD);
  assert(llrintf128(x) == 2LL);
  return 0;
}
