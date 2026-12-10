#include <stdlib.h>

int g;

int main(void)
{
  int *p = malloc(sizeof(int));
  *p = 1;
  g = *p;
  __CPROVER_assert(g == 1, "g");
  return 0;
}
