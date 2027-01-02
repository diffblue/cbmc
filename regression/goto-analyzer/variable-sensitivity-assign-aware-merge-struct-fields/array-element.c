#include <assert.h>

int global[2];

void f00(void)
{
  global[0] = 0;
}

int main(void)
{
  global[0] = 1;
  global[1] = 1;
  f00();
  global[0] = 2;
  global[1] = 2;
  f00();
  assert(global[1] == 2);
  return 0;
}
