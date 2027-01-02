// N3220 7.24.4.3/3-4: at least 32 functions can be registered with
// at_quick_exit; it returns zero if the registration succeeds, nonzero if it
// fails.  quick_exit calls each function as many times as it was registered.
#include <stdlib.h>

int calls = 0;

void count(void)
{
  ++calls;
}

void check(void)
{
  __CPROVER_assert(calls == 31, "each registration is called");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

int main(void)
{
  int failed = at_quick_exit(check);
  for(int i = 1; i < 32; ++i)
    failed |= at_quick_exit(count);
  __CPROVER_assert(failed == 0, "32 registrations succeed");
#ifdef __CPROVER__
  // CBMC supports exactly 32 registrations: the 33rd fails
  __CPROVER_assert(at_quick_exit(count) != 0, "the 33rd registration fails");
#endif
  quick_exit(0);
}
