#include <stdlib.h>

int *nondet_pointer(void);

int main()
{
  int *start = NULL, *finish = NULL;
  long n = finish - start;
  int *p = malloc((n + 1) * sizeof(int));
  p[0] = 1;
  __CPROVER_assert(n == 0, "difference of identical pointers is zero");

  int *q = nondet_pointer();
  int m = q - q;
  __CPROVER_assert(m == 0, "difference of a pointer and itself is zero");
  return 0;
}
