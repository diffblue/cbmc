// N3220 7.24.4.2, 7.24.4.4/3: the functions registered with atexit are called
// at normal program termination, in the reverse order of their registration;
// 5.1.2.3.4/1: a return from the initial call of main is equivalent to calling
// exit.
#include <stdlib.h>

int order = 0;

void first(void)
{
  order = order * 10 + 1;
  __CPROVER_assert(order == 321, "called in the reverse order of registration");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

void second(void)
{
  order = order * 10 + 2;
}

void third(void)
{
  order = order * 10 + 3;
}

int main(void)
{
  int registered = atexit(first);
  registered |= atexit(second);
  registered |= atexit(third);
  __CPROVER_assert(registered == 0, "registered");
  __CPROVER_assert(order == 0, "not called before termination");
#ifdef CALL_EXIT
  exit(0);
#endif
  return 0;
}
