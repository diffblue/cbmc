#include <limits.h>

// __builtin_constant_p outside constant expressions.  Measured on gcc 10,
// 11, 12, 13, 14 and 16.2 and clang 14, 15, 16, 17, 18, 20 and 23, each at
// -O0, -O1, -O2, -O3 and -Os (65 configurations), the answer for the
// arguments below is 1 in all configurations for constant expressions
// (without undefined evaluation), 0 in all configurations for an evaluated
// side effect (as the GCC manual documents), and otherwise depends on the
// compiler, its version or the optimisation level.  CBMC gives the first
// two exactly and either answer for the others.

static int sv;
enum
{
  E1 = 1
};
struct W
{
  int x;
} wv;
static const int scj = 3;
const int gcj = 4;
int gj = 5;

static inline int f(int x)
{
  return __builtin_constant_p(x);
}

int main(int argc, char **argv)
{
  int j = argc;
  const int cj = 3;
  const int ck = argc;
  const volatile int cvj = 3;
  static const int lscj = 6;
  int arr[3] = {1, 2, 3};
  const int carr[3] = {1, 2, 3};

  // side effects of the argument do not take place
  int i = 0;
  __CPROVER_assert(__builtin_constant_p(i++) == 0, "0: i++");
  __CPROVER_assert(i == 0, "i++ not evaluated");

  // constant expressions
  __CPROVER_assert(__builtin_constant_p(1.0 + 2.0) == 1, "1: 1.0 + 2.0");
  __CPROVER_assert(__builtin_constant_p(1.0f) == 1, "1: 1.0f");
  __CPROVER_assert(__builtin_constant_p("abc") == 1, "1: \"abc\"");
  __CPROVER_assert(__builtin_constant_p(sizeof(j)) == 1, "1: sizeof(j)");
  __CPROVER_assert(__builtin_constant_p(-1 >> 1) == 1, "1: -1 >> 1");
  __CPROVER_assert(__builtin_constant_p(E1) == 1, "1: E1");
  __CPROVER_assert(__builtin_constant_p((char)300) == 1, "1: (char)300");
  __CPROVER_assert(__builtin_constant_p(1 < 2.0) == 1, "1: 1 < 2.0");
  __CPROVER_assert(__builtin_constant_p(!0) == 1, "1: !0");
  __CPROVER_assert(__builtin_constant_p(~0) == 1, "1: ~0");
  __CPROVER_assert(__builtin_constant_p((void *)0) == 1, "1: (void *)0");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_constant_p(j)) == 1,
    "1: __builtin_constant_p(j)");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_inff()) == 1, "1: __builtin_inff()");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("")) == 1, "1: __builtin_nan(\"\")");
  __CPROVER_assert(
    __builtin_constant_p((void *)"abc") == 1, "1: (void *)\"abc\"");
  __CPROVER_assert(__builtin_constant_p(&"abc"[0]) == 1, "1: &\"abc\"[0]");
  __CPROVER_assert(__builtin_constant_p(+3) == 1, "1: +3");
  __CPROVER_assert(__builtin_constant_p((float)3) == 1, "1: (float)3");
  __CPROVER_assert(__builtin_constant_p((_Bool)5) == 1, "1: (_Bool)5");
  __CPROVER_assert(__builtin_constant_p(sizeof(j++)) == 1, "1: sizeof(j++)");
  __CPROVER_assert(
    __builtin_constant_p(_Alignof(int)) == 1, "1: _Alignof(int)");
  __CPROVER_assert(__builtin_constant_p(L"ab") == 1, "1: L\"ab\"");
  __CPROVER_assert(__builtin_constant_p(u8"x") == 1, "1: u8\"x\"");

  // evaluated side effects and volatile reads
  __CPROVER_assert(__builtin_constant_p(j++) == 0, "0: j++");
  __CPROVER_assert(__builtin_constant_p(0 * j++) == 0, "0: 0 * j++");
  __CPROVER_assert(
    __builtin_constant_p(sizeof(int[j])) == 0, "0: sizeof(int[j])");
  __CPROVER_assert(__builtin_constant_p(cvj) == 0, "0: cvj");
  __CPROVER_assert(__builtin_constant_p((j++, 1)) == 0, "0: (j++, 1)");

#ifdef __CPROVER__
  // compilers give either answer: 1 for f(3) when they inline f
  __CPROVER_assert(f(3) != 0, "may be 0: f(3)");
  __CPROVER_assert(f(3) != 1, "may be 1: f(3)");
  __CPROVER_assert(__builtin_constant_p(1 / 0) != 0, "may be 0: 1 / 0");
  __CPROVER_assert(__builtin_constant_p(1 / 0) != 1, "may be 1: 1 / 0");
  __CPROVER_assert(__builtin_constant_p(1 % 0) != 0, "may be 0: 1 % 0");
  __CPROVER_assert(__builtin_constant_p(1 % 0) != 1, "may be 1: 1 % 0");
  __CPROVER_assert(__builtin_constant_p(1 << 40) != 0, "may be 0: 1 << 40");
  __CPROVER_assert(__builtin_constant_p(1 << 40) != 1, "may be 1: 1 << 40");
  __CPROVER_assert(
    __builtin_constant_p(INT_MAX + 1) != 0, "may be 0: INT_MAX + 1");
  __CPROVER_assert(
    __builtin_constant_p(INT_MAX + 1) != 1, "may be 1: INT_MAX + 1");
  __CPROVER_assert(__builtin_constant_p((1, 2)) != 0, "may be 0: (1, 2)");
  __CPROVER_assert(__builtin_constant_p((1, 2)) != 1, "may be 1: (1, 2)");
  __CPROVER_assert(__builtin_constant_p("abc"[1]) != 0, "may be 0: \"abc\"[1]");
  __CPROVER_assert(__builtin_constant_p("abc"[1]) != 1, "may be 1: \"abc\"[1]");
  __CPROVER_assert(
    __builtin_constant_p("abc" + 1) != 0, "may be 0: \"abc\" + 1");
  __CPROVER_assert(
    __builtin_constant_p("abc" + 1) != 1, "may be 1: \"abc\" + 1");
  __CPROVER_assert(__builtin_constant_p(&sv) != 0, "may be 0: &sv");
  __CPROVER_assert(__builtin_constant_p(&sv) != 1, "may be 1: &sv");
  __CPROVER_assert(__builtin_constant_p(&sv + 1) != 0, "may be 0: &sv + 1");
  __CPROVER_assert(__builtin_constant_p(&sv + 1) != 1, "may be 1: &sv + 1");
  __CPROVER_assert(__builtin_constant_p((long)&sv) != 0, "may be 0: (long)&sv");
  __CPROVER_assert(__builtin_constant_p((long)&sv) != 1, "may be 1: (long)&sv");
  __CPROVER_assert(
    __builtin_constant_p(&sv == &sv) != 0, "may be 0: &sv == &sv");
  __CPROVER_assert(
    __builtin_constant_p(&sv == &sv) != 1, "may be 1: &sv == &sv");
  __CPROVER_assert(__builtin_constant_p(main) != 0, "may be 0: main");
  __CPROVER_assert(__builtin_constant_p(main) != 1, "may be 1: main");
  __CPROVER_assert(__builtin_constant_p(j * 0) != 0, "may be 0: j * 0");
  __CPROVER_assert(__builtin_constant_p(j * 0) != 1, "may be 1: j * 0");
  __CPROVER_assert(__builtin_constant_p(j - j) != 0, "may be 0: j - j");
  __CPROVER_assert(__builtin_constant_p(j - j) != 1, "may be 1: j - j");
  __CPROVER_assert(__builtin_constant_p(j & 0) != 0, "may be 0: j & 0");
  __CPROVER_assert(__builtin_constant_p(j & 0) != 1, "may be 1: j & 0");
  __CPROVER_assert(__builtin_constant_p(0 && j) != 0, "may be 0: 0 && j");
  __CPROVER_assert(__builtin_constant_p(0 && j) != 1, "may be 1: 0 && j");
  __CPROVER_assert(__builtin_constant_p(1 || j) != 0, "may be 0: 1 || j");
  __CPROVER_assert(__builtin_constant_p(1 || j) != 1, "may be 1: 1 || j");
  __CPROVER_assert(__builtin_constant_p(1 && j) != 0, "may be 0: 1 && j");
  __CPROVER_assert(__builtin_constant_p(1 && j) != 1, "may be 1: 1 && j");
  __CPROVER_assert(__builtin_constant_p(0 ? j : 1) != 0, "may be 0: 0 ? j : 1");
  __CPROVER_assert(__builtin_constant_p(0 ? j : 1) != 1, "may be 1: 0 ? j : 1");
  __CPROVER_assert(__builtin_constant_p(1 ? j : 0) != 0, "may be 0: 1 ? j : 0");
  __CPROVER_assert(__builtin_constant_p(1 ? j : 0) != 1, "may be 1: 1 ? j : 0");
  __CPROVER_assert(__builtin_constant_p(j ? 1 : 1) != 0, "may be 0: j ? 1 : 1");
  __CPROVER_assert(__builtin_constant_p(j ? 1 : 1) != 1, "may be 1: j ? 1 : 1");
  __CPROVER_assert(__builtin_constant_p(cj) != 0, "may be 0: cj");
  __CPROVER_assert(__builtin_constant_p(cj) != 1, "may be 1: cj");
  __CPROVER_assert(__builtin_constant_p(cj + 1) != 0, "may be 0: cj + 1");
  __CPROVER_assert(__builtin_constant_p(cj + 1) != 1, "may be 1: cj + 1");
  __CPROVER_assert(__builtin_constant_p(wv) != 0, "may be 0: wv");
  __CPROVER_assert(__builtin_constant_p(wv) != 1, "may be 1: wv");
  __CPROVER_assert(__builtin_constant_p(-INT_MIN) != 0, "may be 0: -INT_MIN");
  __CPROVER_assert(__builtin_constant_p(-INT_MIN) != 1, "may be 1: -INT_MIN");
  __CPROVER_assert(
    __builtin_constant_p((int *)0 + 1) != 0, "may be 0: (int *)0 + 1");
  __CPROVER_assert(
    __builtin_constant_p((int *)0 + 1) != 1, "may be 1: (int *)0 + 1");
  __CPROVER_assert(
    __builtin_constant_p((struct W){1}) != 0, "may be 0: (struct W){1}");
  __CPROVER_assert(
    __builtin_constant_p((struct W){1}) != 1, "may be 1: (struct W){1}");
  __CPROVER_assert(
    __builtin_constant_p((struct W){1}.x) != 0, "may be 0: (struct W){1}.x");
  __CPROVER_assert(
    __builtin_constant_p((struct W){1}.x) != 1, "may be 1: (struct W){1}.x");
  __CPROVER_assert(__builtin_constant_p(1.0 / 0.0) != 0, "may be 0: 1.0 / 0.0");
  __CPROVER_assert(__builtin_constant_p(1.0 / 0.0) != 1, "may be 1: 1.0 / 0.0");
  __CPROVER_assert(__builtin_constant_p((int){3}) != 0, "may be 0: (int){3}");
  __CPROVER_assert(__builtin_constant_p((int){3}) != 1, "may be 1: (int){3}");
  __CPROVER_assert(
    __builtin_constant_p((int[]){1, 2}[1]) != 0, "may be 0: (int[]){1, 2}[1]");
  __CPROVER_assert(
    __builtin_constant_p((int[]){1, 2}[1]) != 1, "may be 1: (int[]){1, 2}[1]");
  __CPROVER_assert(
    __builtin_constant_p("abc" + 0) != 0, "may be 0: \"abc\" + 0");
  __CPROVER_assert(
    __builtin_constant_p("abc" + 0) != 1, "may be 1: \"abc\" + 0");
  __CPROVER_assert(__builtin_constant_p(*"abc") != 0, "may be 0: *\"abc\"");
  __CPROVER_assert(__builtin_constant_p(*"abc") != 1, "may be 1: *\"abc\"");
  __CPROVER_assert(__builtin_constant_p(scj) != 0, "may be 0: scj");
  __CPROVER_assert(__builtin_constant_p(scj) != 1, "may be 1: scj");
  __CPROVER_assert(__builtin_constant_p(gcj) != 0, "may be 0: gcj");
  __CPROVER_assert(__builtin_constant_p(gcj) != 1, "may be 1: gcj");
  __CPROVER_assert(__builtin_constant_p(gj) != 0, "may be 0: gj");
  __CPROVER_assert(__builtin_constant_p(gj) != 1, "may be 1: gj");
  __CPROVER_assert(__builtin_constant_p(ck) != 0, "may be 0: ck");
  __CPROVER_assert(__builtin_constant_p(ck) != 1, "may be 1: ck");
  __CPROVER_assert(__builtin_constant_p(lscj) != 0, "may be 0: lscj");
  __CPROVER_assert(__builtin_constant_p(lscj) != 1, "may be 1: lscj");
  __CPROVER_assert(__builtin_constant_p(carr[1]) != 0, "may be 0: carr[1]");
  __CPROVER_assert(__builtin_constant_p(carr[1]) != 1, "may be 1: carr[1]");
  __CPROVER_assert(__builtin_constant_p(arr[1]) != 0, "may be 0: arr[1]");
  __CPROVER_assert(__builtin_constant_p(arr[1]) != 1, "may be 1: arr[1]");
  __CPROVER_assert(__builtin_constant_p((j, 1)) != 0, "may be 0: (j, 1)");
  __CPROVER_assert(__builtin_constant_p((j, 1)) != 1, "may be 1: (j, 1)");
  __CPROVER_assert(__builtin_constant_p(0 && j++) != 0, "may be 0: 0 && j++");
  __CPROVER_assert(__builtin_constant_p(0 && j++) != 1, "may be 1: 0 && j++");
  __CPROVER_assert(
    __builtin_constant_p(1 ? 2 : j++) != 0, "may be 0: 1 ? 2 : j++");
  __CPROVER_assert(
    __builtin_constant_p(1 ? 2 : j++) != 1, "may be 1: 1 ? 2 : j++");
  __CPROVER_assert(__builtin_constant_p(L"ab"[1]) != 0, "may be 0: L\"ab\"[1]");
  __CPROVER_assert(__builtin_constant_p(L"ab"[1]) != 1, "may be 1: L\"ab\"[1]");
  __CPROVER_assert(__builtin_constant_p(&scj) != 0, "may be 0: &scj");
  __CPROVER_assert(__builtin_constant_p(&scj) != 1, "may be 1: &scj");
  __CPROVER_assert(
    __builtin_constant_p(&scj == &scj) != 0, "may be 0: &scj == &scj");
  __CPROVER_assert(
    __builtin_constant_p(&scj == &scj) != 1, "may be 1: &scj == &scj");
  __CPROVER_assert(
    __builtin_constant_p(&arr[1] == &arr[1]) != 0,
    "may be 0: &arr[1] == &arr[1]");
  __CPROVER_assert(
    __builtin_constant_p(&arr[1] == &arr[1]) != 1,
    "may be 1: &arr[1] == &arr[1]");
  __CPROVER_assert(
    __builtin_constant_p(&arr[1] - &arr[0]) != 0,
    "may be 0: &arr[1] - &arr[0]");
  __CPROVER_assert(
    __builtin_constant_p(&arr[1] - &arr[0]) != 1,
    "may be 1: &arr[1] - &arr[0]");
  __CPROVER_assert(
    __builtin_constant_p((long)(int *)0) != 0, "may be 0: (long)(int *)0");
  __CPROVER_assert(
    __builtin_constant_p((long)(int *)0) != 1, "may be 1: (long)(int *)0");
  __CPROVER_assert(
    __builtin_constant_p((char *)0 + 3) != 0, "may be 0: (char *)0 + 3");
  __CPROVER_assert(
    __builtin_constant_p((char *)0 + 3) != 1, "may be 1: (char *)0 + 3");
#endif

  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
