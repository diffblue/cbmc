// Two threads write different elements of a heap-allocated array, each
// at an index that symbolic execution cannot determine. The left-hand
// side of each write is a type cast of an array element (malloc's object
// is an array of unsigned char, the pointer is a pointer to char). Each
// write updates all elements of the array, so it must be atomic, or one
// thread's write is lost.
#include <stdlib.h>

char *a;
_Bool done[2];
int idx[2] = {0, 1};

void worker(int k)
{
  a[idx[k]] = 1;
  done[k] = 1;
}

int main()
{
  a = calloc(2, 1);
  __CPROVER_assume(a != 0);
  for(int k = 0; k < 2; k++)
  {
  __CPROVER_ASYNC_1:
    worker(k);
  }
  __CPROVER_assume(done[0] && done[1]);
  __CPROVER_assert(a[0] == 1 && a[1] == 1, "both writes visible");
  __CPROVER_assert(a[0] != 1, "reachable");
  return 0;
}
