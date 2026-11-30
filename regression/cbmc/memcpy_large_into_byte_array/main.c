#include <string.h>

#define SIZE 65536

static unsigned char from[SIZE];
static unsigned char to[SIZE + 1];
static unsigned char small[512];

int main(int argc, char **argv)
{
  (void)argv;
  from[0] = (unsigned char)argc;

  // not all of `to': each copied element was a `with' nested in the previous
  // one, which the simplifier recursed into until the stack was exhausted
  memcpy(to, from, SIZE);
  __CPROVER_assert(to[0] == (unsigned char)argc, "large copy");

  // at an offset into a smaller array: only the bounds check fails
  if(argc > 1000)
    memcpy(small + 16, from, SIZE);
  else
    memcpy(small + 16, from, 16);
  __CPROVER_assert(small[16] == (unsigned char)argc, "copy at an offset");

  return 0;
}
