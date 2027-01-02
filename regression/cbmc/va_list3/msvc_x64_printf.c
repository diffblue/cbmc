// Visual Studio x64: __CPROVER_printf reads the arguments of a va_list that
// __va_start started.
#include "msvc_x64_va.h"

static void f(const char *fmt, ...)
{
  va_list ap;
  va_start(ap, fmt);
  __CPROVER_printf(fmt, ap);
  va_end(ap);
}

int main(void)
{
  f("PRINT %d %lld %f %s", -123, 456LL, 2.5, "abc");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
