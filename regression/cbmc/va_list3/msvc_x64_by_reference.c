// Visual Studio x64: arguments larger than 8 bytes are passed by reference
// (16 and 64 bytes here): va_arg reads them through their addresses.
#include "msvc_x64_va.h"

struct S
{
  long long a, b;
};

struct T
{
  long long a[8];
};

static int f(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  struct S s = va_arg(ap, struct S);
  struct T t = va_arg(ap, struct T);
  int x = va_arg(ap, int);
  va_end(ap);
  return s.a == 1 && s.b == 2 && t.a[0] == 3 && t.a[7] == 4 && x == 5;
}

int main(void)
{
  struct S s = {1, 2};
  struct T t = {{3, 0, 0, 0, 0, 0, 0, 4}};
  __CPROVER_assert(f(2, s, t, 5), "16 and 64 bytes by reference");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
