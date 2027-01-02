#include <assert.h>

extern int counter;
// defined with return type void in def_void.c
int bump(int);

int main(void)
{
  int (*p)(int) = bump;
  int r = 42;
  r = p(1);
  assert(counter == 1);
  assert(r == 42);
  assert(r != 42);
  return 0;
}
