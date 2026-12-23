#include <stdarg.h>

int main(void)
{
  int base = 10;

  int sum(int n, ...)
  {
    va_list ap;
    va_start(ap, n);
    int s = base;
    for(int i = 0; i < n; ++i)
      s += va_arg(ap, int);
    va_end(ap);
    return s;
  }

  int (*p)(int, ...) = sum;
  __CPROVER_assert(sum(2, 1, 2) == 13, "direct call");
  __CPROVER_assert(p(1, 5) == 15, "call through a pointer");
  return 0;
}
