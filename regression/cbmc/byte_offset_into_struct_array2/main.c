#include <assert.h>
#include <stdint.h>

struct s
{
  uint64_t t;
  uint8_t node[8];
};

unsigned long nondet_unsigned_long(void);

int main(void)
{
  struct s a[2];
  unsigned long i = nondet_unsigned_long();
  __CPROVER_assume(i < 2);
  a[0].node[0] = 0;
  a[1].node[0] = 0;

  // byte offset i * 16 + 8 into a: a[i].node[0], not a[0].node[i * 16]
  uint8_t *p = a[i].node;
  p[0] = 5;
  // false when i == 1
  assert(a[1].node[0] != 5);
}
