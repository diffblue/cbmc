#include <assert.h>
#include <stdint.h>
unsigned long nondet_unsigned_long(void);
int main(void)
{
  uint32_t a[2][2] = {{1, 2}, {3, 4}};
  unsigned long i = nondet_unsigned_long(), j = nondet_unsigned_long();
  __CPROVER_assume(i < 2 && j < 4 && i * 2 + j < 4);
  /* same as i * 8 + j * 4, multiplication of the outer index second */
  uint32_t *p = (uint32_t *)((char *)a + j * 4 + i * 8);
  assert(*p == i * 2 + j + 1);
}
