#include <assert.h>

extern int (*twice_address)();

int twice(int x)
{
  return 2 * x;
}

int main(void)
{
  assert(twice_address(21) == 42);
  return 0;
}
