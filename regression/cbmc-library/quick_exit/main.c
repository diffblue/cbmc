// N3220 7.24.4.3, 7.24.4.7: quick_exit calls the functions registered with
// at_quick_exit, in the reverse order of their registration, and then
// _Exit: no function registered with atexit is called.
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

void registered_with_atexit(void)
{
  __CPROVER_assert(0, "a function registered with atexit is not called");
}

int main(void)
{
  atexit(registered_with_atexit);
  int registered = at_quick_exit(first);
  registered |= at_quick_exit(second);
  registered |= at_quick_exit(third);
  __CPROVER_assert(registered == 0, "registered");
  __CPROVER_assert(order == 0, "not called before quick_exit");
  quick_exit(0);
  __CPROVER_assert(0, "quick_exit does not return");
  return 0;
}
