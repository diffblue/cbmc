#include <stdlib.h>

int main()
{
  char *p = malloc(2);
  char *q = malloc(2);
  __CPROVER_assume(p && q);
  __CPROVER_assume(p[0] == q[0] && p[1] == q[1]);
  __CPROVER_assert(__CPROVER_array_equal(p, q), "equal");
  return 0;
}
