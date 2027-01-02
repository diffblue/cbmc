// A harness dumped as C (--dump-c --harness) does not call the functions to be
// called at termination itself: its own entry point does.
#include <stdlib.h>

int calls = 0;

void handler(void)
{
  ++calls;
}

void check(void)
{
  __CPROVER_assert(calls == 1, "called once");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

int main(void)
{
  atexit(check);
  atexit(handler);
  return 0;
}
