#include <stdint.h>

uint8_t other[8];
uint8_t raw[8];

int main()
{
  _Bool c;
  raw[4] = 42;

  // The value set of p contains raw at offset 4 and other at offset -1.
  uint8_t *p = !c ? raw + 4 : other - 1;
  uint8_t v = *p;

  // If c holds, p points out of bounds of other, so v is unconstrained.
  __CPROVER_assert(!c || v == 42, "v is raw[4] even if c holds");
  return 0;
}
