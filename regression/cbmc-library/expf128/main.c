#include <assert.h>

__CPROVER_Float128 expf128(__CPROVER_Float128);

int main(void)
{
  __CPROVER_Float128 e = expf128(1);
  assert(e > 2.713 && e < 2.886);
  assert(expf128(-__CPROVER_inff128()) == 0);
  assert(expf128(__CPROVER_inff128()) == __CPROVER_inff128());
  return 0;
}
