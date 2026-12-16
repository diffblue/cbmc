#include <stddef.h>

void foo(int *p, int *q)
  __CPROVER_assigns(__CPROVER_object_whole(p), __CPROVER_object_from(q))
{
  if(p != NULL)
    *p = 1;
  if(q != NULL)
    *q = 2;
}

int main()
{
  int x = 0;
  int y = 0;
  int c1, c2;
  foo(c1 ? &x : NULL, c2 ? &y : NULL);
  return 0;
}
