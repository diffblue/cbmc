#include <stdlib.h>
#include <string.h>

int main(void)
{
  unsigned n;
  __CPROVER_assume(n > 0 && n <= 8);
  char *p = malloc(n);
  if(p == NULL)
    return 1;
  memset(p, 1, n);
  __CPROVER_assert(p[0] == 1, "first byte set");
  free(p);
  return 0;
}
