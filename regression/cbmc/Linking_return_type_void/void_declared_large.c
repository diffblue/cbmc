#include <assert.h>

extern int counter;

struct large
{
  long value[3];
};

// defined with return type void in def_void.c
struct large bump(int);

int main(void)
{
  bump(1);
  assert(counter == 1);
  return 0;
}
