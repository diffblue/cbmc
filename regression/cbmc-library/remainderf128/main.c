#include <assert.h>

__CPROVER_Float128 remainderf128(__CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  __CPROVER_Float128 p100 = (__CPROVER_Float128)0x1p100;

  // 3 / 2 rounds to the even integer 2
  assert(remainderf128(3, 2) == -1);
  assert(remainderf128(-3, 2) == 1);
  // 2^100 + 1 and 2^100 + 3 round to 2^100 in the x87 extended format
  assert(remainderf128(p100 + 1, 2) == 1);
  assert(remainderf128(p100 + 3, 2) == -1);
  return 0;
}
