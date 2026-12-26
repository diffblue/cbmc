// N3220 7.24.4.2/3-4: at least 32 functions can be registered; atexit returns
// nonzero if the registration fails.  The model supports exactly 32.
#include <stdlib.h>

int calls = 0;

void check(void)
{
  __CPROVER_assert(calls == 31, "every registered function is called");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

void count(void)
{
  ++calls;
}

int main(void)
{
  int failed = atexit(check);
  for(int i = 0; i < 31; ++i)
    failed |= atexit(count);
  __CPROVER_assert(failed == 0, "32 functions registered");
  __CPROVER_assert(atexit(count) != 0, "the 33rd registration fails");
  return 0;
}
