#include <stdlib.h>

int main()
{
  int *start = NULL, *finish = NULL;
  long n = finish - start;
  int *p = malloc((n + 1) * sizeof(int));
  p[0] = 1;
  __CPROVER_assert(n == 0, "difference of identical pointers is zero");
  return 0;
}
