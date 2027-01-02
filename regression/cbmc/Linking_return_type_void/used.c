#include <assert.h>

extern int counter;
int bump(int);

int main(void)
{
  int r = 42;
  r = bump(1);
  assert(counter == 1);
  assert(r == 42);
  assert(r != 42);
  return 0;
}
