#include <assert.h>
#include <stdint.h>

unsigned long nondet_unsigned_long(void);

int main(void)
{
  uint32_t a[2][2] = {{1, 2}, {3, 4}};
  unsigned long i = nondet_unsigned_long();
  unsigned long j = nondet_unsigned_long();
  // only the first choice writes a[1][0], from row 0
  __CPROVER_assume((i == 0 && j == 2) || (i == 1 && j == 1));

  uint32_t *p = (uint32_t *)((char *)a + i * 8 + j * 4);
  *p = 9;
  // false when i == 0 and j == 2
  assert(a[1][0] != 9);
}
