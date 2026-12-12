#include <stdarg.h>
#include <stdio.h>

int wrapper(char *buf, const char *fmt, ...)
{
  va_list list;
  va_start(list, fmt);
  int r = vsprintf(buf, fmt, list);
  va_end(list);
  return r;
}

int main()
{
  char result[8];
  int r = wrapper(result, "%c-%u", 'a', 12u);
  __CPROVER_assert(r == 4, "four characters");
  __CPROVER_assert(result[4] == 0, "terminated");
  return 0;
}
