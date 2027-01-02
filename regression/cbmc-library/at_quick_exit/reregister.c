// N3220 7.24.4.3/3, 7.24.4.7/3: a function registered while quick_exit calls
// the registered functions is called next.  CBMC supports 32 registrations
// in total: the functions registered during quick_exit count towards them, so
// that quick_exit calls each function that was registered.
#include <stdlib.h>

int calls = 0;
int failed = 0;

void count(void)
{
  ++calls;
}

void reregister(void)
{
  if(at_quick_exit(count) != 0)
    ++failed;
}

void check(void)
{
  __CPROVER_assert(
    calls + failed == 31,
    "each function registered during quick_exit is called");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

int main(void)
{
  at_quick_exit(check);
  for(int i = 1; i < 32; ++i)
    at_quick_exit(reregister);
  quick_exit(0);
}
