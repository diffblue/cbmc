#include <assert.h>
#include <fenv.h>

long long int llroundf128(__CPROVER_Float128);

int main(void)
{
  // 2.5 - 2^-100 rounds to 2.5 in the x87 extended format, a tie
  __CPROVER_Float128 y = (__CPROVER_Float128)2.5 - (__CPROVER_Float128)0x1p-100;
  assert(llroundf128(y) == 2LL);
  assert(llroundf128(-y) == -2LL);
  assert(llroundf128((__CPROVER_Float128)2.5) == 3LL);
  assert(llroundf128(-(__CPROVER_Float128)2.5) == -3LL);

  // 2^40 + 0.5 - 2^-60 rounds to 2^40 + 0.5 in the x87 extended format
  __CPROVER_Float128 z = (__CPROVER_Float128)0x1p40 + (__CPROVER_Float128)0.5 -
                         (__CPROVER_Float128)0x1p-60;
  assert(llroundf128(z) == (1LL << 40));

  // the rounding mode does not matter
  fesetround(FE_DOWNWARD);
  assert(llroundf128(y) == 2LL);
  return 0;
}
