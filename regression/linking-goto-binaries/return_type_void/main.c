#include <assert.h>

extern int counter;
// defined with return type void in other.c
int bump(int);

int main(void)
{
  bump(1);
  (void)bump(2);
  int r = 42;
  r = bump(3);
  assert(counter == 6);
  assert(r == 42);
  assert(r != 42);
  return 0;
}
