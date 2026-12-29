// Visual Studio x64: scalars of 4 and 8 bytes are passed by value, a struct
// of 72 bytes by reference.
#include "msvc_x64_va.h"

struct S
{
  long long a[9];
};

static int f(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  int i = va_arg(ap, int);
  long long l = va_arg(ap, long long);
  double d = va_arg(ap, double);
  int *p = va_arg(ap, int *);
  struct S s = va_arg(ap, struct S);
  int x = va_arg(ap, int);
  va_end(ap);
  return i == -1 && l == 2 && d == 2.5 && *p == 3 && s.a[0] == 4 &&
         s.a[8] == 5 && x == 6;
}

int main(void)
{
  int three = 3;
  struct S s = {{4, 0, 0, 0, 0, 0, 0, 0, 5}};
  __CPROVER_assert(
    f(5, -1, 2LL, 2.5, &three, s, 6),
    "scalars by value, 72 bytes by reference");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
