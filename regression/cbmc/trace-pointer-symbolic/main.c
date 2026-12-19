#include <stdlib.h>

int global;

void f(void)
{
}

int main()
{
  int *h = malloc(16);
  int *h2 = h + 3;
  void *v = (char *)&global + 2;
  void (*fp)(void) = f;
  __CPROVER_assert(0, "show the trace");
  return 0;
}
