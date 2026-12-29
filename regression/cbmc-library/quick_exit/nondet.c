// N3220 7.24.4.7/3: the functions registered with at_quick_exit are called in
// the reverse order of their registration, also when whether a function is
// registered depends on the input.
#include <stdlib.h>

int order = 0;

void check(void)
{
  order = order * 10 + 1;
  __CPROVER_assert(
    order == 1 || order == 21 || order == 31 || order == 321,
    "called in the reverse order of registration");
  __CPROVER_assert(order != 321, "WRONG (must FAIL)");
}

void second(void)
{
  order = order * 10 + 2;
}

void third(void)
{
  order = order * 10 + 3;
}

int main(int argc, char *argv[])
{
  (void)argv;
  at_quick_exit(check);
  if(argc > 1)
    at_quick_exit(second);
  if(argc > 2)
    at_quick_exit(third);
  quick_exit(0);
}
