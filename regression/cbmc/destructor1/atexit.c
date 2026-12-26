// GCC's destructor functions run after the functions registered with atexit,
// also those registered by a constructor function, when main returns and in
// exit (as glibc runs them).
#include <stdlib.h>

int order = 0;

void registered_first(void)
{
  order = order * 10 + 2;
}

void registered_last(void)
{
  order = order * 10 + 1;
}

__attribute__((constructor)) void initialize(void)
{
  atexit(registered_first);
}

__attribute__((destructor)) void finalize(void)
{
  order = order * 10 + 3;
  __CPROVER_assert(order == 123, "after the registered functions");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

int main(void)
{
  atexit(registered_last);
#ifdef CALL_EXIT
  exit(0);
#endif
  return 0;
}
