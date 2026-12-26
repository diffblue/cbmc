// N3220 7.24.4.4/3: a function registered while the registered functions are
// called is called after any registered function that had already been called
// at the time it was registered, i.e. next.
#include <stdlib.h>

int order = 0;

void check(void)
{
  order = order * 10 + 1;
  __CPROVER_assert(order == 321, "registered during termination: called next");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

void g(void)
{
  order = order * 10 + 2;
}

void f(void)
{
  order = order * 10 + 3;
  atexit(g);
}

int main(void)
{
  atexit(check);
  atexit(f);
  return 0;
}
