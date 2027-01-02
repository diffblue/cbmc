#include <stddef.h>

unsigned nondet_unsigned(void);

int main(void)
{
  unsigned i = nondet_unsigned();
  __CPROVER_assume(i < 2);

  // Pointers converted from integers: with the default 8 object bits, the
  // object of such a pointer is given by the top 8 bits of the integer, so
  // p and q point to different objects (2 and 3).
  char *ps[2] = {(char *)((size_t)2 << 56), (char *)((size_t)2 << 56)};
  char *qs[2] = {(char *)((size_t)3 << 56), (char *)((size_t)3 << 56)};
  char *p = ps[i];
  char *q = qs[i];
  __CPROVER_assert(!__CPROVER_same_object(p, q), "different objects");
  __CPROVER_assert(__CPROVER_same_object(p, p + 1), "same object");

  return 0;
}
