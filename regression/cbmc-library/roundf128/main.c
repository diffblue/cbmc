#include <assert.h>

__CPROVER_Float128 roundf128(__CPROVER_Float128);

int main(void)
{
  __CPROVER_Float128 p100 = (__CPROVER_Float128)0x1p100;

  // 2^100 + 0.5 rounds to 2^100, and 0.5 - 2^-100 to 0.5, in the x87
  // extended format
  __CPROVER_Float128 y = p100 + (__CPROVER_Float128)0.5;
  assert(roundf128(y) == p100 + 1);
  assert(roundf128(-y) == -(p100 + 1));
  assert(
    roundf128((__CPROVER_Float128)0.5 - (__CPROVER_Float128)0x1p-100) == 0);
  assert(roundf128((__CPROVER_Float128)2.5) == 3);
  assert(__CPROVER_signf128(roundf128(-(__CPROVER_Float128)0.0)));
  return 0;
}
