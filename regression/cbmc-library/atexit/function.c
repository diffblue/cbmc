// With --function, the functions registered with atexit are called when the
// entry function returns, as when main returns (N3220 5.1.2.3.4/1).
#include <stdlib.h>

void handler(void)
{
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

void entry(void)
{
  atexit(handler);
}
