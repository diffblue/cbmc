// A destructor function that calls exit ends the program: the destructor
// functions are not called again (glibc calls them once).
#include <stdlib.h>

int finalized = 0;

__attribute__((destructor)) void finalize(void)
{
  ++finalized;
  __CPROVER_assert(finalized == 1, "called once");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  exit(1);
}

int main(void)
{
  return 0;
}
