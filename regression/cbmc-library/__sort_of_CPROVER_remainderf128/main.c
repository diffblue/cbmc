#include <assert.h>

__CPROVER_Float128
__sort_of_CPROVER_remainderf128(int, __CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  __CPROVER_Float128 p100 = (__CPROVER_Float128)0x1p100;

  // 2^100 + 1 and 2^100 + 3 round to 2^100 in the x87 extended format
  __CPROVER_Float128 y = p100 + 1;
  // to nearest (0): (2^100 + 1) / 2 rounds to the even 2^99
  assert(__sort_of_CPROVER_remainderf128(0, y, 2) == 1);
  // to nearest (0): (2^100 + 3) / 2 rounds to the even 2^99 + 2
  assert(__sort_of_CPROVER_remainderf128(0, y + 2, 2) == -1);
  // toward zero (3): (2^100 + 3) / 2 rounds to 2^99 + 1
  assert(__sort_of_CPROVER_remainderf128(3, y + 2, 2) == 1);
  assert(__sort_of_CPROVER_remainderf128(0, 0, 2) == 0);
  assert(__sort_of_CPROVER_remainderf128(0, y, __CPROVER_inff128()) == y);
  return 0;
}
