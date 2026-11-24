#include <assert.h>

extern int counter;
// declared without a prototype, defined with return type void in def_void.c
int bump();

int main(void)
{
  int r = bump(1);
  assert(counter == 1);
  assert(r == 42);
  assert(r != 42);
  return 0;
}
