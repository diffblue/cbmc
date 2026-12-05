#include <assert.h>
#include <stdint.h>

struct s
{
  uint32_t a;
  uint16_t arr[2];
  uint16_t tail[2];
};

unsigned long nondet_unsigned_long(void);

int main(void)
{
  struct s x = {0, {1, 2}, {3, 4}};
  unsigned long i = nondet_unsigned_long();
  __CPROVER_assume(i < 4);

  // halfword i after x.a: x.arr[i] for i < 2, then x.tail[i - 2]
  uint16_t *p = (uint16_t *)((char *)&x + 4 + i * 2);
  assert(*p == i + 1);
}
