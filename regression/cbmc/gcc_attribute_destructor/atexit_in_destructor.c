// A function that a destructor function registers with atexit is called after
// the destructor functions (as glibc calls it).
#include <stdlib.h>

int order = 0;

void registered_by_destructor(void)
{
  order = order * 10 + 2;
  __CPROVER_assert(order == 12, "called after the destructor function");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

__attribute__((destructor)) void finalize(void)
{
  order = order * 10 + 1;
  atexit(registered_by_destructor);
}

int main(void)
{
  return 0;
}
