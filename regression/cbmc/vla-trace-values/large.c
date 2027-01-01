#include <stdlib.h>

// Arrays whose size the model determines, but which are too large to show
// all elements.
int main(void)
{
  unsigned long n;
  __CPROVER_assume(n > 100000000ul);
  char *p = malloc(n);
  __CPROVER_assume(p != 0);
  p[5] = 42;
  char b[n];
  b[7] = 3;
  __CPROVER_array_set(b, 1);
  __CPROVER_assert(0, "expected to fail");
  return 0;
}
