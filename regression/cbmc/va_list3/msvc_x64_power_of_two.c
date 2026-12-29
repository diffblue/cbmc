// Visual Studio x64: an argument of at most 8 bytes whose size is not 1, 2,
// 4 or 8 (3 and 6 bytes here) is passed by reference: va_arg reads it
// through its address.
#include "msvc_x64_va.h"

struct S
{
  char c[3];
};

struct T
{
  short s[3];
};

static int f(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  struct S s = va_arg(ap, struct S);
  struct T t = va_arg(ap, struct T);
  int x = va_arg(ap, int);
  va_end(ap);
  return s.c[0] == 1 && s.c[2] == 2 && t.s[0] == 3 && t.s[2] == 4 && x == 5;
}

int main(void)
{
  struct S s = {{1, 0, 2}};
  struct T t = {{3, 0, 4}};
  __CPROVER_assert(f(2, s, t, 5), "3 and 6 bytes by reference");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
