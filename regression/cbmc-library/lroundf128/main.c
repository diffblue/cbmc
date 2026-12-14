#include <assert.h>
#include <fenv.h>

long int lroundf128(__CPROVER_Float128);

int main(void)
{
  // 2.5 - 2^-100 rounds to 2.5 in the x87 extended format, a tie
  __CPROVER_Float128 y = (__CPROVER_Float128)2.5 - (__CPROVER_Float128)0x1p-100;
  assert(lroundf128(y) == 2L);
  assert(lroundf128(-y) == -2L);
  assert(lroundf128((__CPROVER_Float128)2.5) == 3L);
  assert(lroundf128(-(__CPROVER_Float128)2.5) == -3L);

  // the rounding mode does not matter
  fesetround(FE_DOWNWARD);
  assert(lroundf128(y) == 2L);
  return 0;
}
