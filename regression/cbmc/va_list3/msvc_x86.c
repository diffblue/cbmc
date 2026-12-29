// Visual Studio x86 (vadefs.h, the _M_IX86 case): va_start takes the address
// after the last named parameter, va_arg reads each argument in place and
// advances by its size rounded up to a multiple of 4.
typedef char *va_list;
#define INTSIZEOF(n) ((sizeof(n) + sizeof(int) - 1) & ~(sizeof(int) - 1))
#define va_start(ap, v) ((void)((ap) = (char *)&(v) + INTSIZEOF(v)))
#define va_arg(ap, t) (*(t *)(((ap) += INTSIZEOF(t)) - INTSIZEOF(t)))
#define va_end(ap) ((void)((ap) = (va_list)0))

static int f(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  int x = va_arg(ap, int);
  double d = va_arg(ap, double);
  int y = va_arg(ap, int);
  va_end(ap);
  return x == 1 && d == 2.5 && y == 3;
}

int main(void)
{
  __CPROVER_assert(f(3, 1, 2.5, 3), "arguments read in place");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
