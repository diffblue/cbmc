#include <stddef.h>
#include <wchar.h>

// __builtin_object_size outside constant expressions.  Measured on gcc 10,
// 11, 12, 13, 14 and 16.2 and clang 14, 15, 16, 17, 18, 20 and 23, each at
// -O0, -O1, -O2, -O3 and -Os (65 configurations), the answers below the
// "exact" comment are the same in all configurations: the target is the
// address of an object, of a member or of an element with constant indices,
// with constant pointer arithmetic for types 0 and 2.  CBMC gives these
// exactly.  The others depend on the compiler, its version or the
// optimisation level; CBMC allows any answer within the bounds that all
// configurations respect, and so every answer that was measured.
struct S
{
  int a;
  char b[8];
} s, sa[3];
struct T
{
  int n;
  char d[1];
} t;
union U
{
  int i;
  char c[6];
} u;
struct F
{
  int n;
  char d[];
} f;
struct G
{
  char x[3];
  struct S in;
  char y;
} g;
struct H
{
  char r[2][4];
  int z;
} h;
char gbuf[7];

int main(int argc, char **argv)
{
  char buf[10], buf2[20];
  int ibuf[4];
  int x;
  char m2[3][4];
  char *p = buf;
  char v[(argc & 7) + 1];

  // the argument is not evaluated, and the answer is "don't know"
  char *q = buf;
  __CPROVER_assert(__builtin_object_size(q++, 0) == (size_t)-1, "q++, 0");
  __CPROVER_assert(q == buf, "q++ not evaluated");

  // exact
  __CPROVER_assert(__builtin_object_size(buf, 0) == 10, "buf, 0");
  __CPROVER_assert(__builtin_object_size(buf, 1) == 10, "buf, 1");
  __CPROVER_assert(__builtin_object_size(buf, 2) == 10, "buf, 2");
  __CPROVER_assert(__builtin_object_size(buf, 3) == 10, "buf, 3");
  __CPROVER_assert(__builtin_object_size(buf + 3, 0) == 7, "buf + 3, 0");
  __CPROVER_assert(__builtin_object_size(buf + 3, 2) == 7, "buf + 3, 2");
  __CPROVER_assert(__builtin_object_size(&buf[3], 0) == 7, "&buf[3], 0");
  __CPROVER_assert(__builtin_object_size(&buf[3], 1) == 7, "&buf[3], 1");
  __CPROVER_assert(__builtin_object_size(&buf[3], 2) == 7, "&buf[3], 2");
  __CPROVER_assert(__builtin_object_size(&buf[3], 3) == 7, "&buf[3], 3");
  __CPROVER_assert(__builtin_object_size(buf + 10, 0) == 0, "buf + 10, 0");
  __CPROVER_assert(__builtin_object_size(buf + 10, 2) == 0, "buf + 10, 2");
  __CPROVER_assert(__builtin_object_size(&buf, 0) == 10, "&buf, 0");
  __CPROVER_assert(__builtin_object_size(&buf, 1) == 10, "&buf, 1");
  __CPROVER_assert(__builtin_object_size(&buf, 2) == 10, "&buf, 2");
  __CPROVER_assert(__builtin_object_size(&buf, 3) == 10, "&buf, 3");
  __CPROVER_assert(
    __builtin_object_size((void *)buf, 0) == 10, "(void *)buf, 0");
  __CPROVER_assert(
    __builtin_object_size((void *)buf, 1) == 10, "(void *)buf, 1");
  __CPROVER_assert(
    __builtin_object_size((void *)buf, 2) == 10, "(void *)buf, 2");
  __CPROVER_assert(
    __builtin_object_size((void *)buf, 3) == 10, "(void *)buf, 3");
  __CPROVER_assert(__builtin_object_size(ibuf + 1, 0) == 12, "ibuf + 1, 0");
  __CPROVER_assert(__builtin_object_size(ibuf + 1, 2) == 12, "ibuf + 1, 2");
  __CPROVER_assert(__builtin_object_size(&x, 0) == 4, "&x, 0");
  __CPROVER_assert(__builtin_object_size(&x, 1) == 4, "&x, 1");
  __CPROVER_assert(__builtin_object_size(&x, 2) == 4, "&x, 2");
  __CPROVER_assert(__builtin_object_size(&x, 3) == 4, "&x, 3");
  __CPROVER_assert(
    __builtin_object_size((char *)&x + 1, 0) == 3, "(char *)&x + 1, 0");
  __CPROVER_assert(
    __builtin_object_size((char *)&x + 1, 2) == 3, "(char *)&x + 1, 2");
  __CPROVER_assert(__builtin_object_size(&s, 0) == 12, "&s, 0");
  __CPROVER_assert(__builtin_object_size(&s, 1) == 12, "&s, 1");
  __CPROVER_assert(__builtin_object_size(&s, 2) == 12, "&s, 2");
  __CPROVER_assert(__builtin_object_size(&s, 3) == 12, "&s, 3");
  __CPROVER_assert(__builtin_object_size(s.b, 0) == 8, "s.b, 0");
  __CPROVER_assert(__builtin_object_size(s.b, 1) == 8, "s.b, 1");
  __CPROVER_assert(__builtin_object_size(s.b, 2) == 8, "s.b, 2");
  __CPROVER_assert(__builtin_object_size(s.b, 3) == 8, "s.b, 3");
  __CPROVER_assert(__builtin_object_size(&s.a, 0) == 12, "&s.a, 0");
  __CPROVER_assert(__builtin_object_size(&s.a, 1) == 4, "&s.a, 1");
  __CPROVER_assert(__builtin_object_size(&s.a, 2) == 12, "&s.a, 2");
  __CPROVER_assert(__builtin_object_size(&s.a, 3) == 4, "&s.a, 3");
  __CPROVER_assert(__builtin_object_size(&s.b[2], 0) == 6, "&s.b[2], 0");
  __CPROVER_assert(__builtin_object_size(&s.b[2], 1) == 6, "&s.b[2], 1");
  __CPROVER_assert(__builtin_object_size(&s.b[2], 2) == 6, "&s.b[2], 2");
  __CPROVER_assert(__builtin_object_size(&s.b[2], 3) == 6, "&s.b[2], 3");
  __CPROVER_assert(__builtin_object_size(&sa[1], 0) == 24, "&sa[1], 0");
  __CPROVER_assert(__builtin_object_size(&sa[1], 1) == 24, "&sa[1], 1");
  __CPROVER_assert(__builtin_object_size(&sa[1], 2) == 24, "&sa[1], 2");
  __CPROVER_assert(__builtin_object_size(&sa[1], 3) == 24, "&sa[1], 3");
  __CPROVER_assert(__builtin_object_size(&sa[1].b, 0) == 20, "&sa[1].b, 0");
  __CPROVER_assert(__builtin_object_size(&sa[1].b, 1) == 8, "&sa[1].b, 1");
  __CPROVER_assert(__builtin_object_size(&sa[1].b, 2) == 20, "&sa[1].b, 2");
  __CPROVER_assert(__builtin_object_size(&sa[1].b, 3) == 8, "&sa[1].b, 3");
  __CPROVER_assert(
    __builtin_object_size(sa[1].b + 1, 0) == 19, "sa[1].b + 1, 0");
  __CPROVER_assert(
    __builtin_object_size(sa[1].b + 1, 2) == 19, "sa[1].b + 1, 2");
  __CPROVER_assert(__builtin_object_size("abc", 0) == 4, "\"abc\", 0");
  __CPROVER_assert(__builtin_object_size("abc", 1) == 4, "\"abc\", 1");
  __CPROVER_assert(__builtin_object_size("abc", 2) == 4, "\"abc\", 2");
  __CPROVER_assert(__builtin_object_size("abc", 3) == 4, "\"abc\", 3");
  __CPROVER_assert(__builtin_object_size("abc" + 1, 0) == 3, "\"abc\" + 1, 0");
  __CPROVER_assert(__builtin_object_size("abc" + 1, 2) == 3, "\"abc\" + 1, 2");
  __CPROVER_assert(__builtin_object_size(L"ab", 0) == 12, "L\"ab\", 0");
  __CPROVER_assert(__builtin_object_size(L"ab", 1) == 12, "L\"ab\", 1");
  __CPROVER_assert(__builtin_object_size(L"ab", 2) == 12, "L\"ab\", 2");
  __CPROVER_assert(__builtin_object_size(L"ab", 3) == 12, "L\"ab\", 3");
  __CPROVER_assert(__builtin_object_size(gbuf, 0) == 7, "gbuf, 0");
  __CPROVER_assert(__builtin_object_size(gbuf, 1) == 7, "gbuf, 1");
  __CPROVER_assert(__builtin_object_size(gbuf, 2) == 7, "gbuf, 2");
  __CPROVER_assert(__builtin_object_size(gbuf, 3) == 7, "gbuf, 3");
  __CPROVER_assert(__builtin_object_size(m2[1], 0) == 8, "m2[1], 0");
  __CPROVER_assert(__builtin_object_size(m2[1], 2) == 8, "m2[1], 2");
  __CPROVER_assert(__builtin_object_size(&m2[1][2], 0) == 6, "&m2[1][2], 0");
  __CPROVER_assert(__builtin_object_size(&m2[1][2], 1) == 2, "&m2[1][2], 1");
  __CPROVER_assert(__builtin_object_size(&m2[1][2], 2) == 6, "&m2[1][2], 2");
  __CPROVER_assert(__builtin_object_size(&m2[1][2], 3) == 2, "&m2[1][2], 3");
  __CPROVER_assert(__builtin_object_size(t.d, 0) == 4, "t.d, 0");
  __CPROVER_assert(__builtin_object_size(t.d, 1) == 1, "t.d, 1");
  __CPROVER_assert(__builtin_object_size(t.d, 2) == 4, "t.d, 2");
  __CPROVER_assert(__builtin_object_size(t.d, 3) == 1, "t.d, 3");
  __CPROVER_assert(__builtin_object_size(u.c, 0) == 8, "u.c, 0");
  __CPROVER_assert(__builtin_object_size(u.c, 1) == 6, "u.c, 1");
  __CPROVER_assert(__builtin_object_size(u.c, 2) == 8, "u.c, 2");
  __CPROVER_assert(__builtin_object_size(u.c, 3) == 6, "u.c, 3");
  __CPROVER_assert(__builtin_object_size(&u.c[1], 0) == 7, "&u.c[1], 0");
  __CPROVER_assert(__builtin_object_size(&u.c[1], 1) == 5, "&u.c[1], 1");
  __CPROVER_assert(__builtin_object_size(&u.c[1], 2) == 7, "&u.c[1], 2");
  __CPROVER_assert(__builtin_object_size(&u.c[1], 3) == 5, "&u.c[1], 3");
  __CPROVER_assert(__builtin_object_size(buf + 11, 0) == 0, "buf + 11, 0");
  __CPROVER_assert(__builtin_object_size(buf + 11, 2) == 0, "buf + 11, 2");
  __CPROVER_assert(__builtin_object_size(&s.b[9], 0) == 0, "&s.b[9], 0");
  __CPROVER_assert(__builtin_object_size(&s.b[9], 1) == 0, "&s.b[9], 1");
  __CPROVER_assert(__builtin_object_size(&s.b[9], 2) == 0, "&s.b[9], 2");
  __CPROVER_assert(__builtin_object_size(&s.b[9], 3) == 0, "&s.b[9], 3");
  __CPROVER_assert(__builtin_object_size(s.b + 9, 0) == 0, "s.b + 9, 0");
  __CPROVER_assert(__builtin_object_size(s.b + 9, 2) == 0, "s.b + 9, 2");
  __CPROVER_assert(__builtin_object_size(f.d, 0) == 0, "f.d, 0");
  __CPROVER_assert(__builtin_object_size(f.d, 1) == 0, "f.d, 1");
  __CPROVER_assert(__builtin_object_size(f.d, 2) == 0, "f.d, 2");
  __CPROVER_assert(__builtin_object_size(f.d, 3) == 0, "f.d, 3");
  __CPROVER_assert(__builtin_object_size(&f, 0) == 4, "&f, 0");
  __CPROVER_assert(__builtin_object_size(&f, 1) == 4, "&f, 1");
  __CPROVER_assert(__builtin_object_size(&f, 2) == 4, "&f, 2");
  __CPROVER_assert(__builtin_object_size(&f, 3) == 4, "&f, 3");
  __CPROVER_assert(__builtin_object_size(&g.in.b[1], 0) == 11, "&g.in.b[1], 0");
  __CPROVER_assert(__builtin_object_size(&g.in.b[1], 1) == 7, "&g.in.b[1], 1");
  __CPROVER_assert(__builtin_object_size(&g.in.b[1], 2) == 11, "&g.in.b[1], 2");
  __CPROVER_assert(__builtin_object_size(&g.in.b[1], 3) == 7, "&g.in.b[1], 3");
  __CPROVER_assert(__builtin_object_size(&g.in, 0) == 16, "&g.in, 0");
  __CPROVER_assert(__builtin_object_size(&g.in, 1) == 12, "&g.in, 1");
  __CPROVER_assert(__builtin_object_size(&g.in, 2) == 16, "&g.in, 2");
  __CPROVER_assert(__builtin_object_size(&g.in, 3) == 12, "&g.in, 3");
  __CPROVER_assert(__builtin_object_size(&g.y, 0) == 4, "&g.y, 0");
  __CPROVER_assert(__builtin_object_size(&g.y, 1) == 1, "&g.y, 1");
  __CPROVER_assert(__builtin_object_size(&g.y, 2) == 4, "&g.y, 2");
  __CPROVER_assert(__builtin_object_size(&g.y, 3) == 1, "&g.y, 3");
  __CPROVER_assert(
    __builtin_object_size((char *)&g.in + 2, 0) == 14, "(char *)&g.in + 2, 0");
  __CPROVER_assert(
    __builtin_object_size((char *)&g.in + 2, 2) == 14, "(char *)&g.in + 2, 2");
  __CPROVER_assert(__builtin_object_size(&*buf, 0) == 10, "&*buf, 0");
  __CPROVER_assert(__builtin_object_size(&*buf, 1) == 10, "&*buf, 1");
  __CPROVER_assert(__builtin_object_size(&*buf, 2) == 10, "&*buf, 2");
  __CPROVER_assert(__builtin_object_size(&*buf, 3) == 10, "&*buf, 3");
  __CPROVER_assert(
    __builtin_object_size(&buf[1] + 2, 0) == 7, "&buf[1] + 2, 0");
  __CPROVER_assert(
    __builtin_object_size(&buf[1] + 2, 2) == 7, "&buf[1] + 2, 2");
  __CPROVER_assert(
    __builtin_object_size((int *)buf + 1, 0) == 6, "(int *)buf + 1, 0");
  __CPROVER_assert(
    __builtin_object_size((int *)buf + 1, 2) == 6, "(int *)buf + 1, 2");
  __CPROVER_assert(__builtin_object_size(&argv, 0) == 8, "&argv, 0");
  __CPROVER_assert(__builtin_object_size(&argv, 1) == 8, "&argv, 1");
  __CPROVER_assert(__builtin_object_size(&argv, 2) == 8, "&argv, 2");
  __CPROVER_assert(__builtin_object_size(&argv, 3) == 8, "&argv, 3");
  __CPROVER_assert(__builtin_object_size(&m2[1][0], 0) == 8, "&m2[1][0], 0");
  __CPROVER_assert(__builtin_object_size(&m2[1][0], 1) == 4, "&m2[1][0], 1");
  __CPROVER_assert(__builtin_object_size(&m2[1][0], 2) == 8, "&m2[1][0], 2");
  __CPROVER_assert(__builtin_object_size(&m2[1][0], 3) == 4, "&m2[1][0], 3");
  __CPROVER_assert(__builtin_object_size(&m2[1], 0) == 8, "&m2[1], 0");
  __CPROVER_assert(__builtin_object_size(&m2[1], 1) == 8, "&m2[1], 1");
  __CPROVER_assert(__builtin_object_size(&m2[1], 2) == 8, "&m2[1], 2");
  __CPROVER_assert(__builtin_object_size(&m2[1], 3) == 8, "&m2[1], 3");
  __CPROVER_assert(__builtin_object_size(*(m2 + 1), 0) == 8, "*(m2 + 1), 0");
  __CPROVER_assert(__builtin_object_size(*(m2 + 1), 2) == 8, "*(m2 + 1), 2");
  __CPROVER_assert(__builtin_object_size(h.r[1], 0) == 8, "h.r[1], 0");
  __CPROVER_assert(__builtin_object_size(h.r[1], 1) == 4, "h.r[1], 1");
  __CPROVER_assert(__builtin_object_size(h.r[1], 2) == 8, "h.r[1], 2");
  __CPROVER_assert(__builtin_object_size(h.r[1], 3) == 4, "h.r[1], 3");
  __CPROVER_assert(__builtin_object_size(&h.r[1][0], 0) == 8, "&h.r[1][0], 0");
  __CPROVER_assert(__builtin_object_size(&h.r[1][0], 1) == 4, "&h.r[1][0], 1");
  __CPROVER_assert(__builtin_object_size(&h.r[1][0], 2) == 8, "&h.r[1][0], 2");
  __CPROVER_assert(__builtin_object_size(&h.r[1][0], 3) == 4, "&h.r[1][0], 3");
  __CPROVER_assert(__builtin_object_size(&h.r[1][1], 0) == 7, "&h.r[1][1], 0");
  __CPROVER_assert(__builtin_object_size(&h.r[1][1], 1) == 3, "&h.r[1][1], 1");
  __CPROVER_assert(__builtin_object_size(&h.r[1][1], 2) == 7, "&h.r[1][1], 2");
  __CPROVER_assert(__builtin_object_size(&h.r[1][1], 3) == 3, "&h.r[1][1], 3");
  __CPROVER_assert(__builtin_object_size(&s.b[0], 0) == 8, "&s.b[0], 0");
  __CPROVER_assert(__builtin_object_size(&s.b[0], 1) == 8, "&s.b[0], 1");
  __CPROVER_assert(__builtin_object_size(&s.b[0], 2) == 8, "&s.b[0], 2");
  __CPROVER_assert(__builtin_object_size(&s.b[0], 3) == 8, "&s.b[0], 3");
  __CPROVER_assert(__builtin_object_size(buf + 0, 0) == 10, "buf + 0, 0");
  __CPROVER_assert(__builtin_object_size(buf + 0, 1) == 10, "buf + 0, 1");
  __CPROVER_assert(__builtin_object_size(buf + 0, 2) == 10, "buf + 0, 2");
  __CPROVER_assert(__builtin_object_size(buf + 0, 3) == 10, "buf + 0, 3");
  __CPROVER_assert(
    __builtin_object_size(1 ? buf : buf2, 0) == 10, "1 ? buf : buf2, 0");
  __CPROVER_assert(
    __builtin_object_size(1 ? buf : buf2, 1) == 10, "1 ? buf : buf2, 1");
  __CPROVER_assert(
    __builtin_object_size(1 ? buf : buf2, 2) == 10, "1 ? buf : buf2, 2");
  __CPROVER_assert(
    __builtin_object_size(1 ? buf : buf2, 3) == 10, "1 ? buf : buf2, 3");
  __CPROVER_assert(
    __builtin_object_size((argc, buf), 0) == 10, "(argc, buf), 0");
  __CPROVER_assert(
    __builtin_object_size((argc, buf), 1) == 10, "(argc, buf), 1");
  __CPROVER_assert(
    __builtin_object_size((argc, buf), 2) == 10, "(argc, buf), 2");
  __CPROVER_assert(
    __builtin_object_size((argc, buf), 3) == 10, "(argc, buf), 3");

#ifdef __CPROVER__
  // every measured answer is possible
  __CPROVER_assert(
    __builtin_object_size(buf + 3, 1) != (size_t)-1, "admits -1: buf + 3, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + 3, 1) != 7, "admits 7: buf + 3, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + 3, 3) != 0, "admits 0: buf + 3, 3");
  __CPROVER_assert(
    __builtin_object_size(buf + 3, 3) != 7, "admits 7: buf + 3, 3");
  __CPROVER_assert(
    __builtin_object_size(buf + 10, 1) != (size_t)-1, "admits -1: buf + 10, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + 10, 1) != 0, "admits 0: buf + 10, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + 10, 3) != 0, "admits 0: buf + 10, 3");
  __CPROVER_assert(
    __builtin_object_size(ibuf + 1, 1) != (size_t)-1, "admits -1: ibuf + 1, 1");
  __CPROVER_assert(
    __builtin_object_size(ibuf + 1, 1) != 12, "admits 12: ibuf + 1, 1");
  __CPROVER_assert(
    __builtin_object_size(ibuf + 1, 3) != 0, "admits 0: ibuf + 1, 3");
  __CPROVER_assert(
    __builtin_object_size(ibuf + 1, 3) != 12, "admits 12: ibuf + 1, 3");
  __CPROVER_assert(
    __builtin_object_size((char *)&x + 1, 1) != (size_t)-1,
    "admits -1: (char *)&x + 1, 1");
  __CPROVER_assert(
    __builtin_object_size((char *)&x + 1, 1) != 3,
    "admits 3: (char *)&x + 1, 1");
  __CPROVER_assert(
    __builtin_object_size((char *)&x + 1, 3) != 0,
    "admits 0: (char *)&x + 1, 3");
  __CPROVER_assert(
    __builtin_object_size((char *)&x + 1, 3) != 3,
    "admits 3: (char *)&x + 1, 3");
  __CPROVER_assert(
    __builtin_object_size(sa[1].b + 1, 1) != (size_t)-1,
    "admits -1: sa[1].b + 1, 1");
  __CPROVER_assert(
    __builtin_object_size(sa[1].b + 1, 1) != 7, "admits 7: sa[1].b + 1, 1");
  __CPROVER_assert(
    __builtin_object_size(sa[1].b + 1, 3) != 0, "admits 0: sa[1].b + 1, 3");
  __CPROVER_assert(
    __builtin_object_size(sa[1].b + 1, 3) != 7, "admits 7: sa[1].b + 1, 3");
  __CPROVER_assert(
    __builtin_object_size(sa[1].b + 1, 3) != 19, "admits 19: sa[1].b + 1, 3");
  __CPROVER_assert(
    __builtin_object_size("abc" + 1, 1) != (size_t)-1,
    "admits -1: \"abc\" + 1, 1");
  __CPROVER_assert(
    __builtin_object_size("abc" + 1, 1) != 3, "admits 3: \"abc\" + 1, 1");
  __CPROVER_assert(
    __builtin_object_size("abc" + 1, 3) != 0, "admits 0: \"abc\" + 1, 3");
  __CPROVER_assert(
    __builtin_object_size("abc" + 1, 3) != 3, "admits 3: \"abc\" + 1, 3");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 0) != (size_t)-1,
    "admits -1: (char[5]){0}, 0");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 0) != 5, "admits 5: (char[5]){0}, 0");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 1) != (size_t)-1,
    "admits -1: (char[5]){0}, 1");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 1) != 5, "admits 5: (char[5]){0}, 1");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 2) != 0, "admits 0: (char[5]){0}, 2");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 2) != 5, "admits 5: (char[5]){0}, 2");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 3) != 0, "admits 0: (char[5]){0}, 3");
  __CPROVER_assert(
    __builtin_object_size((char[5]){0}, 3) != 5, "admits 5: (char[5]){0}, 3");
  __CPROVER_assert(__builtin_object_size(m2[1], 1) != 4, "admits 4: m2[1], 1");
  __CPROVER_assert(__builtin_object_size(m2[1], 1) != 8, "admits 8: m2[1], 1");
  __CPROVER_assert(__builtin_object_size(m2[1], 3) != 4, "admits 4: m2[1], 3");
  __CPROVER_assert(__builtin_object_size(m2[1], 3) != 8, "admits 8: m2[1], 3");
  __CPROVER_assert(
    __builtin_object_size(p, 0) != (size_t)-1, "admits -1: p, 0");
  __CPROVER_assert(__builtin_object_size(p, 0) != 10, "admits 10: p, 0");
  __CPROVER_assert(
    __builtin_object_size(p, 1) != (size_t)-1, "admits -1: p, 1");
  __CPROVER_assert(__builtin_object_size(p, 1) != 10, "admits 10: p, 1");
  __CPROVER_assert(__builtin_object_size(p, 2) != 0, "admits 0: p, 2");
  __CPROVER_assert(__builtin_object_size(p, 2) != 10, "admits 10: p, 2");
  __CPROVER_assert(__builtin_object_size(p, 3) != 0, "admits 0: p, 3");
  __CPROVER_assert(__builtin_object_size(p, 3) != 10, "admits 10: p, 3");
  __CPROVER_assert(
    __builtin_object_size(buf + argc, 0) != (size_t)-1,
    "admits -1: buf + argc, 0");
  __CPROVER_assert(
    __builtin_object_size(buf + argc, 0) != 10, "admits 10: buf + argc, 0");
  __CPROVER_assert(
    __builtin_object_size(buf + argc, 1) != (size_t)-1,
    "admits -1: buf + argc, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + argc, 1) != 10, "admits 10: buf + argc, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + argc, 2) != 0, "admits 0: buf + argc, 2");
  __CPROVER_assert(
    __builtin_object_size(buf + argc, 3) != 0, "admits 0: buf + argc, 3");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 0) != (size_t)-1,
    "admits -1: argc ? buf : buf2, 0");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 0) != 20,
    "admits 20: argc ? buf : buf2, 0");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 1) != (size_t)-1,
    "admits -1: argc ? buf : buf2, 1");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 1) != 10,
    "admits 10: argc ? buf : buf2, 1");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 1) != 20,
    "admits 20: argc ? buf : buf2, 1");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 2) != 0,
    "admits 0: argc ? buf : buf2, 2");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 2) != 10,
    "admits 10: argc ? buf : buf2, 2");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 3) != 0,
    "admits 0: argc ? buf : buf2, 3");
  __CPROVER_assert(
    __builtin_object_size(argc ? buf : buf2, 3) != 10,
    "admits 10: argc ? buf : buf2, 3");
  __CPROVER_assert(
    __builtin_object_size(v, 0) != (size_t)-1, "admits -1: v, 0");
  __CPROVER_assert(
    __builtin_object_size(v, 1) != (size_t)-1, "admits -1: v, 1");
  __CPROVER_assert(__builtin_object_size(v, 2) != 0, "admits 0: v, 2");
  __CPROVER_assert(__builtin_object_size(v, 3) != 0, "admits 0: v, 3");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 0) != (size_t)-1, "admits -1: buf - 1, 0");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 0) != 0, "admits 0: buf - 1, 0");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 0) != 11, "admits 11: buf - 1, 0");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 1) != (size_t)-1, "admits -1: buf - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 1) != 0, "admits 0: buf - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 1) != 11, "admits 11: buf - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 2) != 0, "admits 0: buf - 1, 2");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 2) != 11, "admits 11: buf - 1, 2");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 3) != 0, "admits 0: buf - 1, 3");
  __CPROVER_assert(
    __builtin_object_size(buf - 1, 3) != 11, "admits 11: buf - 1, 3");
  __CPROVER_assert(
    __builtin_object_size(buf + 11, 1) != (size_t)-1, "admits -1: buf + 11, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + 11, 1) != 0, "admits 0: buf + 11, 1");
  __CPROVER_assert(
    __builtin_object_size(buf + 11, 3) != 0, "admits 0: buf + 11, 3");
  __CPROVER_assert(
    __builtin_object_size(s.b + 9, 1) != (size_t)-1, "admits -1: s.b + 9, 1");
  __CPROVER_assert(
    __builtin_object_size(s.b + 9, 1) != 0, "admits 0: s.b + 9, 1");
  __CPROVER_assert(
    __builtin_object_size(s.b + 9, 3) != 0, "admits 0: s.b + 9, 3");
  __CPROVER_assert(
    __builtin_object_size((char *)&g.in + 2, 1) != (size_t)-1,
    "admits -1: (char *)&g.in + 2, 1");
  __CPROVER_assert(
    __builtin_object_size((char *)&g.in + 2, 1) != 10,
    "admits 10: (char *)&g.in + 2, 1");
  __CPROVER_assert(
    __builtin_object_size((char *)&g.in + 2, 1) != 14,
    "admits 14: (char *)&g.in + 2, 1");
  __CPROVER_assert(
    __builtin_object_size((char *)&g.in + 2, 3) != 0,
    "admits 0: (char *)&g.in + 2, 3");
  __CPROVER_assert(
    __builtin_object_size((char *)&g.in + 2, 3) != 14,
    "admits 14: (char *)&g.in + 2, 3");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 0) != (size_t)-1,
    "admits -1: &((struct S *)buf)->b, 0");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 0) != 6,
    "admits 6: &((struct S *)buf)->b, 0");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 1) != (size_t)-1,
    "admits -1: &((struct S *)buf)->b, 1");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 1) != 6,
    "admits 6: &((struct S *)buf)->b, 1");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 2) != 0,
    "admits 0: &((struct S *)buf)->b, 2");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 2) != 6,
    "admits 6: &((struct S *)buf)->b, 2");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 3) != 0,
    "admits 0: &((struct S *)buf)->b, 3");
  __CPROVER_assert(
    __builtin_object_size(&((struct S *)buf)->b, 3) != 6,
    "admits 6: &((struct S *)buf)->b, 3");
  __CPROVER_assert(
    __builtin_object_size(&buf[1] + 2, 1) != (size_t)-1,
    "admits -1: &buf[1] + 2, 1");
  __CPROVER_assert(
    __builtin_object_size(&buf[1] + 2, 1) != 7, "admits 7: &buf[1] + 2, 1");
  __CPROVER_assert(
    __builtin_object_size(&buf[1] + 2, 3) != 0, "admits 0: &buf[1] + 2, 3");
  __CPROVER_assert(
    __builtin_object_size(&buf[1] + 2, 3) != 7, "admits 7: &buf[1] + 2, 3");
  __CPROVER_assert(
    __builtin_object_size((int *)buf + 1, 1) != (size_t)-1,
    "admits -1: (int *)buf + 1, 1");
  __CPROVER_assert(
    __builtin_object_size((int *)buf + 1, 1) != 6,
    "admits 6: (int *)buf + 1, 1");
  __CPROVER_assert(
    __builtin_object_size((int *)buf + 1, 3) != 0,
    "admits 0: (int *)buf + 1, 3");
  __CPROVER_assert(
    __builtin_object_size((int *)buf + 1, 3) != 6,
    "admits 6: (int *)buf + 1, 3");
  __CPROVER_assert(
    __builtin_object_size(argv, 0) != (size_t)-1, "admits -1: argv, 0");
  __CPROVER_assert(
    __builtin_object_size(argv, 1) != (size_t)-1, "admits -1: argv, 1");
  __CPROVER_assert(__builtin_object_size(argv, 2) != 0, "admits 0: argv, 2");
  __CPROVER_assert(__builtin_object_size(argv, 3) != 0, "admits 0: argv, 3");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 0) != (size_t)-1,
    "admits -1: &s.b[2] - 1, 0");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 0) != 7, "admits 7: &s.b[2] - 1, 0");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 1) != (size_t)-1,
    "admits -1: &s.b[2] - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 1) != 7, "admits 7: &s.b[2] - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 2) != 0, "admits 0: &s.b[2] - 1, 2");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 2) != 7, "admits 7: &s.b[2] - 1, 2");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 3) != 0, "admits 0: &s.b[2] - 1, 3");
  __CPROVER_assert(
    __builtin_object_size(&s.b[2] - 1, 3) != 7, "admits 7: &s.b[2] - 1, 3");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 0) != (size_t)-1, "admits -1: s.b - 1, 0");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 0) != 9, "admits 9: s.b - 1, 0");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 1) != (size_t)-1, "admits -1: s.b - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 1) != 8, "admits 8: s.b - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 1) != 9, "admits 9: s.b - 1, 1");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 2) != 0, "admits 0: s.b - 1, 2");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 2) != 9, "admits 9: s.b - 1, 2");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 3) != 0, "admits 0: s.b - 1, 3");
  __CPROVER_assert(
    __builtin_object_size(s.b - 1, 3) != 9, "admits 9: s.b - 1, 3");
  __CPROVER_assert(
    __builtin_object_size(*(m2 + 1), 1) != (size_t)-1,
    "admits -1: *(m2 + 1), 1");
  __CPROVER_assert(
    __builtin_object_size(*(m2 + 1), 1) != 4, "admits 4: *(m2 + 1), 1");
  __CPROVER_assert(
    __builtin_object_size(*(m2 + 1), 1) != 8, "admits 8: *(m2 + 1), 1");
  __CPROVER_assert(
    __builtin_object_size(*(m2 + 1), 3) != 0, "admits 0: *(m2 + 1), 3");
  __CPROVER_assert(
    __builtin_object_size(*(m2 + 1), 3) != 4, "admits 4: *(m2 + 1), 3");
  __CPROVER_assert(
    __builtin_object_size(*(m2 + 1), 3) != 8, "admits 8: *(m2 + 1), 3");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 0) != (size_t)-1,
    "admits -1: argc > 100 ? buf + 2 : buf2 + 15, 0");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 0) != 8,
    "admits 8: argc > 100 ? buf + 2 : buf2 + 15, 0");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 1) != (size_t)-1,
    "admits -1: argc > 100 ? buf + 2 : buf2 + 15, 1");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 1) != 5,
    "admits 5: argc > 100 ? buf + 2 : buf2 + 15, 1");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 1) != 8,
    "admits 8: argc > 100 ? buf + 2 : buf2 + 15, 1");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 2) != 0,
    "admits 0: argc > 100 ? buf + 2 : buf2 + 15, 2");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 2) != 5,
    "admits 5: argc > 100 ? buf + 2 : buf2 + 15, 2");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 3) != 0,
    "admits 0: argc > 100 ? buf + 2 : buf2 + 15, 3");
  __CPROVER_assert(
    __builtin_object_size(argc > 100 ? buf + 2 : buf2 + 15, 3) != 5,
    "admits 5: argc > 100 ? buf + 2 : buf2 + 15, 3");
#endif

  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
