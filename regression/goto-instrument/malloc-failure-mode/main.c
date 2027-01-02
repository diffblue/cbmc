#include <stdlib.h>

int main(void)
{
  int *p = malloc(sizeof(int));
  __CPROVER_assert(p != NULL, "malloc does not fail");
  return 0;
}
