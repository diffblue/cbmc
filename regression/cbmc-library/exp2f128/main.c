#include <assert.h>

__CPROVER_Float128 exp2f128(__CPROVER_Float128);

int main(void)
{
  __CPROVER_Float128 two = exp2f128(1);
  assert(two > 1.999 && two < 2.001);
  return 0;
}
