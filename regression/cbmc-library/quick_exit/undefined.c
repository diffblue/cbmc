// N3220 7.24.4.4/2, 7.24.4.7/2: a program that calls exit or quick_exit more
// than once, or calls both, has undefined behavior; 5.1.2.3.4/1: the return
// from the initial call of main is equivalent to calling exit.  Each macro
// selects one such program.
#include <stdlib.h>

void call_exit(void)
{
  exit(0);
}

void call_quick_exit(void)
{
  quick_exit(0);
}

int main(void)
{
#if defined(EXIT_IN_QUICK_EXIT)
  at_quick_exit(call_exit);
  quick_exit(0);
#elif defined(QUICK_EXIT_IN_EXIT)
  atexit(call_quick_exit);
  exit(0);
#elif defined(QUICK_EXIT_AFTER_MAIN)
  atexit(call_quick_exit);
#elif defined(EXIT_IN_EXIT)
  atexit(call_exit);
  exit(0);
#elif defined(EXIT_AFTER_MAIN)
  atexit(call_exit);
#else
  at_quick_exit(call_quick_exit);
  quick_exit(0);
#endif
  return 0;
}
