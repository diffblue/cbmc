#include <assert.h>

__CPROVER_Float128 fmodf128(__CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  assert(fmodf128(3, 2) == 1);
  assert(fmodf128(-3, 2) == -1);
  return 0;
}
