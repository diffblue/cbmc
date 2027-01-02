// The functions registered under conditions that depend on the input (argc)
// are called at termination, in the reverse order of their registration,
// without an unwinding bound.
#include <stdlib.h>

int order = 0;
int a = 0, b = 0;

void check(void)
{
  order = order * 10 + 1;
  __CPROVER_assert(
    order == (a ? (b ? 4321 : 421) : (b ? 321 : 21)),
    "the functions registered are called");
  __CPROVER_assert(0, "WRONG (must FAIL)");
}

void two(void)
{
  order = order * 10 + 2;
}

void three(void)
{
  order = order * 10 + 3;
}

void four(void)
{
  order = order * 10 + 4;
}

int main(int argc, char *argv[])
{
  (void)argv;
  a = argc > 2;
  b = argc > 1;
  atexit(check);
  atexit(two);
  if(b)
    atexit(three);
  if(a)
    atexit(four);
  return 0;
}
