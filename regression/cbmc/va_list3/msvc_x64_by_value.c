// Visual Studio x64: a struct or union of 1, 2, 4 or 8 bytes is passed by
// value, and va_arg reads its bytes as the struct or union.
#include "msvc_x64_va.h"

struct A
{
  char c;
};

struct B
{
  short s;
};

struct C
{
  int i;
};

struct D
{
  int i, j;
};

struct E
{
  int *p;
};

union U
{
  long long x;
  unsigned char c[8];
};

static int f(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  struct A a = va_arg(ap, struct A);
  struct B b = va_arg(ap, struct B);
  struct C c = va_arg(ap, struct C);
  struct D d = va_arg(ap, struct D);
  struct E e = va_arg(ap, struct E);
  union U u = va_arg(ap, union U);
  int x = va_arg(ap, int);
  va_end(ap);
  return a.c == 1 && b.s == 2 && c.i == 3 && d.i == 4 && d.j == 5 &&
         *e.p == 6 && u.c[0] == 7 && u.c[7] == 8 && x == 9;
}

int main(void)
{
  int six = 6;
  struct A a = {1};
  struct B b = {2};
  struct C c = {3};
  struct D d = {4, 5};
  struct E e = {&six};
  union U u;
  u.x = 0;
  u.c[0] = 7;
  u.c[7] = 8;
  __CPROVER_assert(f(6, a, b, c, d, e, u, 9), "structs and a union by value");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
