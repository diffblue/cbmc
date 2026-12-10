#include <stdint.h>

struct Small
{
  uint8_t a;
  uint8_t b;
};

struct Big
{
  uint8_t a;
  uint8_t b;
  uint8_t c;
  uint8_t d;
};

union Tail
{
  struct Big big;
  struct Small small;
};

uint8_t nondet_u8(void);

int main(void)
{
  uint8_t b = nondet_u8();
  union Tail u;
  u = (union Tail){.small = {0x11, b}};

  // Bytes inside the active member must still match exactly.
  __CPROVER_assert(u.big.a == 0x11, "in-range constant preserved");
  __CPROVER_assert(u.big.b == b, "in-range symbolic preserved");

  // Bytes past the active member payload (offset 2 >= sizeof(struct Small))
  // remain unconstrained nondet; both assertions below must fail.
  __CPROVER_assert(u.big.c == 0, "tail byte is not forced to zero");
  __CPROVER_assert(u.big.c == 0x11, "tail byte is not aliased to active data");
  return 0;
}
