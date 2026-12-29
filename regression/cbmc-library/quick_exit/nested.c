// N3220 7.24.4.7/3: a function registered while quick_exit calls the
// registered functions is called after any registered function that had
// already been called at the time it was registered, i.e. next.
#include <stdlib.h>

int order = 0;

void check(void)
{
  order = order * 10 + 1;
  __CPROVER_assert(order == 321, "registered during quick_exit: called next");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

void g(void)
{
  order = order * 10 + 2;
}

void f(void)
{
  order = order * 10 + 3;
  at_quick_exit(g);
}

int main(void)
{
  at_quick_exit(check);
  at_quick_exit(f);
  quick_exit(0);
}
