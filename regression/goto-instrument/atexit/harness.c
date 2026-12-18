// A harness dumped as C (--dump-c --harness) does not call the functions to be
// called at termination itself: its own entry point does, once.
#include <stdlib.h>

int calls = 0;
int finalized = 0;

void handler(void)
{
  ++calls;
}

__attribute__((destructor)) void finalize(void)
{
  ++finalized;
  __CPROVER_assert(calls == 1 && finalized == 1, "called once");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

int main(void)
{
  atexit(handler);
  return 0;
}
