#include <stdarg.h>
#include <stdlib.h>

void __CPROVER_printf_read_arguments(const char *fmt, va_list ap);

void read_arguments(const char *fmt, ...)
{
  va_list ap;
  va_start(ap, fmt);
  __CPROVER_printf_read_arguments(fmt, ap);
  va_end(ap);
}

int main()
{
  char *p = malloc(4);
  if(p == NULL)
    return 0;
  p[0] = 0;

  // the arguments of the conversions before %s are skipped
  read_arguments("%d %ld %*d %5.2f %% %s", 1, 2L, 3, 4, 5.0, p); // safe

  free(p);
  read_arguments("%d %s", 1, p); // use after free

  return 0;
}
