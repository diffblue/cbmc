#include <limits.h>

// __builtin_constant_p outside constant expressions.  Measured on gcc 10,
// 11, 12, 13, 14 and 16.2 and clang 14, 15, 16, 17, 18, 20 and 23 (for some
// arguments only on gcc 13 and 14 and clang 18 and 20, or on gcc 15.2 and
// clang 21.1), each at -O0, -O1, -O2, -O3 and -Os, the answer for the
// arguments below is 1 in all
// configurations for constant expressions (whose evaluation is defined and
// raises no floating-point exception; the operand that a constant condition
// discards does not matter), 0 in all configurations for an evaluated side
// effect other than a call of a named function or a statement expression
// (as the GCC manual documents; a side effect under a condition is evaluated
// only if no compiler knows the condition), and otherwise depends on the
// compiler, its version or the optimisation level.  CBMC gives the first two
// exactly and either answer for the others.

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

__attribute__((const)) static inline int three(void)
{
  return 3;
}

int (*fp)(void) = three;
static int (*const cfp)(void) = three;
volatile int va[2];
volatile struct W vw;
int g;

// __builtin_constant_p of a nested __builtin_constant_p as a condition
static inline int nested(int x)
{
  return __builtin_constant_p(__builtin_constant_p(x) ? g : 1);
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
  int k = argc;
  unsigned char uc = argc;
  _Bool b = argc;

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
  __CPROVER_assert(__builtin_constant_p(0 && j) == 1, "1: 0 && j");
  __CPROVER_assert(__builtin_constant_p(1 || j) == 1, "1: 1 || j");
  __CPROVER_assert(__builtin_constant_p(0 ? j : 1) == 1, "1: 0 ? j : 1");
  __CPROVER_assert(__builtin_constant_p(0 && j++) == 1, "1: 0 && j++");
  __CPROVER_assert(__builtin_constant_p(1 ? 2 : j++) == 1, "1: 1 ? 2 : j++");
  __CPROVER_assert(__builtin_constant_p(1.0 / 3.0) == 1, "1: 1.0 / 3.0");
  __CPROVER_assert(__builtin_constant_p(1.0 + 2.0i) == 1, "1: 1.0 + 2.0i");
  __CPROVER_assert(
    __builtin_constant_p((_Complex float)-2.0i) == 1,
    "1: (_Complex float)-2.0i");
  __CPROVER_assert(
    __builtin_constant_p((double)(1.0 - 2.0i)) == 1, "1: (double)(1.0 - 2.0i)");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("") + 1) == 1,
    "1: __builtin_nan(\"\") + 1");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("") == 1.0) == 1,
    "1: __builtin_nan(\"\") == 1.0");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_inf() + 1) == 1, "1: __builtin_inf() + 1");
  __CPROVER_assert(__builtin_constant_p((float)1e300) == 1, "1: (float)1e300");
  __CPROVER_assert(
    __builtin_constant_p(0 ? 1.0 / 0.0 : 1.0) == 1, "1: 0 ? 1.0 / 0.0 : 1.0");
  // conversions of a string literal that keep its address
  __CPROVER_assert(__builtin_constant_p((long)"abc") == 1, "1: (long)\"abc\"");
  __CPROVER_assert(
    __builtin_constant_p((int *)"abc") == 1, "1: (int *)\"abc\"");
  __CPROVER_assert(
    __builtin_constant_p((_Bool) "abc") == 1, "1: (_Bool)\"abc\"");
  __CPROVER_assert(__builtin_constant_p(!"abc") == 1, "1: !\"abc\"");
  // __builtin_nan with an empty or a numeric payload
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("0x7")) == 1,
    "1: __builtin_nan(\"0x7\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("12")) == 1, "1: __builtin_nan(\"12\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nanf("017")) == 1,
    "1: __builtin_nanf(\"017\")");
  __CPROVER_assert(
    __builtin_constant_p(__real__(1.0 + 2.0i)) == 1, "1: __real__(1.0 + 2.0i)");
  __CPROVER_assert(
    __builtin_constant_p(__imag__(1.0 + 2.0i)) == 1, "1: __imag__(1.0 + 2.0i)");

  // evaluated side effects and volatile reads
  __CPROVER_assert(__builtin_constant_p(j++) == 0, "0: j++");
  __CPROVER_assert(__builtin_constant_p(0 * j++) == 0, "0: 0 * j++");
  __CPROVER_assert(__builtin_constant_p(cvj) == 0, "0: cvj");
  __CPROVER_assert(__builtin_constant_p((j++, 1)) == 0, "0: (j++, 1)");
  __CPROVER_assert(__builtin_constant_p(va[0]) == 0, "0: va[0]");
  __CPROVER_assert(__builtin_constant_p(vw.x) == 0, "0: vw.x");
  __CPROVER_assert(__builtin_constant_p(fp()) == 0, "0: fp()");
  __CPROVER_assert(
    __builtin_constant_p(({
      j++;
      3;
    })) == 0,
    "0: ({ j++; 3; })");
  __CPROVER_assert(
    __builtin_constant_p(three() + j++) == 0, "0: three() + j++");
  // a side effect under a condition that no compiler knows is evaluated
  __CPROVER_assert(__builtin_constant_p(j && j++) == 0, "0: j && j++");
  __CPROVER_assert(__builtin_constant_p(!j ? 1 : j++) == 0, "0: !j ? 1 : j++");
  __CPROVER_assert(
    __builtin_constant_p(j == 0 || j++) == 0, "0: j == 0 || j++");
  __CPROVER_assert(
    __builtin_constant_p(j < 3 ? k++ : 1) == 0, "0: j < 3 ? k++ : 1");
  __CPROVER_assert(
    __builtin_constant_p(3 < j ? k++ : 1) == 0, "0: 3 < j ? k++ : 1");
  __CPROVER_assert(
    __builtin_constant_p(uc != 255 ? k++ : 1) == 0, "0: uc != 255 ? k++ : 1");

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
  __CPROVER_assert(__builtin_constant_p(1 && j) != 0, "may be 0: 1 && j");
  __CPROVER_assert(__builtin_constant_p(1 && j) != 1, "may be 1: 1 && j");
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
  __CPROVER_assert(__builtin_constant_p(0.0 / 0.0) != 0, "may be 0: 0.0 / 0.0");
  __CPROVER_assert(__builtin_constant_p(0.0 / 0.0) != 1, "may be 1: 0.0 / 0.0");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_inf() / 0.0) != 0,
    "may be 0: __builtin_inf() / 0.0");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_inf() / 0.0) != 1,
    "may be 1: __builtin_inf() / 0.0");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_inf() - __builtin_inf()) != 0,
    "may be 0: __builtin_inf() - __builtin_inf()");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_inf() - __builtin_inf()) != 1,
    "may be 1: __builtin_inf() - __builtin_inf()");
  __CPROVER_assert(
    __builtin_constant_p(1e308 * 10) != 0, "may be 0: 1e308 * 10");
  __CPROVER_assert(
    __builtin_constant_p(1e308 * 10) != 1, "may be 1: 1e308 * 10");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("") < 1.0) != 0,
    "may be 0: __builtin_nan(\"\") < 1.0");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("") < 1.0) != 1,
    "may be 1: __builtin_nan(\"\") < 1.0");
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
  // __func__ names a const-qualified array, which is not a string literal
  __CPROVER_assert(__builtin_constant_p(__func__) != 0, "may be 0: __func__");
  __CPROVER_assert(__builtin_constant_p(__func__) != 1, "may be 1: __func__");
  __CPROVER_assert(
    __builtin_constant_p(__FUNCTION__) != 0, "may be 0: __FUNCTION__");
  __CPROVER_assert(
    __builtin_constant_p(__FUNCTION__) != 1, "may be 1: __FUNCTION__");
  __CPROVER_assert(
    __builtin_constant_p(__PRETTY_FUNCTION__) != 0,
    "may be 0: __PRETTY_FUNCTION__");
  __CPROVER_assert(
    __builtin_constant_p(__PRETTY_FUNCTION__) != 1,
    "may be 1: __PRETTY_FUNCTION__");
  // conversions of a string literal that do not keep its address
  __CPROVER_assert(
    __builtin_constant_p((char)"abc") != 0, "may be 0: (char)\"abc\"");
  __CPROVER_assert(
    __builtin_constant_p((char)"abc") != 1, "may be 1: (char)\"abc\"");
  __CPROVER_assert(
    __builtin_constant_p((short)"abc") != 0, "may be 0: (short)\"abc\"");
  __CPROVER_assert(
    __builtin_constant_p((short)"abc") != 1, "may be 1: (short)\"abc\"");
  __CPROVER_assert(
    __builtin_constant_p((double)(long)"abc") != 0,
    "may be 0: (double)(long)\"abc\"");
  __CPROVER_assert(
    __builtin_constant_p((double)(long)"abc") != 1,
    "may be 1: (double)(long)\"abc\"");
  // __builtin_nan with another payload remains a call, which gcc folds for
  // "-1" (clang does not)
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("abc")) != 0,
    "may be 0: __builtin_nan(\"abc\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("abc")) != 1,
    "may be 1: __builtin_nan(\"abc\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nanf("1x")) != 0,
    "may be 0: __builtin_nanf(\"1x\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nanf("1x")) != 1,
    "may be 1: __builtin_nanf(\"1x\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("-1")) != 0,
    "may be 0: __builtin_nan(\"-1\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("-1")) != 1,
    "may be 1: __builtin_nan(\"-1\")");
  // a nested __builtin_constant_p as a condition: gcc -O0 answers 1, gcc
  // -O1 and clang 0
  __CPROVER_assert(nested(3) != 0, "may be 0: nested(3)");
  __CPROVER_assert(nested(3) != 1, "may be 1: nested(3)");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_constant_p(j) ? j++ : 1) != 0,
    "may be 0: __builtin_constant_p(j) ? j++ : 1");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_constant_p(j) ? j++ : 1) != 1,
    "may be 1: __builtin_constant_p(j) ? j++ : 1");
  // calls through the address of a function or a const function pointer:
  // gcc -O1 and clang -O1 answer 1 for (*three)(), gcc -O1 for cfp()
  __CPROVER_assert(
    __builtin_constant_p((*three)()) != 0, "may be 0: (*three)()");
  __CPROVER_assert(
    __builtin_constant_p((*three)()) != 1, "may be 1: (*three)()");
  __CPROVER_assert(
    __builtin_constant_p((&three)()) != 0, "may be 0: (&three)()");
  __CPROVER_assert(
    __builtin_constant_p((&three)()) != 1, "may be 1: (&three)()");
  __CPROVER_assert(__builtin_constant_p(cfp()) != 0, "may be 0: cfp()");
  __CPROVER_assert(__builtin_constant_p(cfp()) != 1, "may be 1: cfp()");
  // the quotient of INT_MIN % -1 is not representable, which makes both
  // INT_MIN / -1 and INT_MIN % -1 undefined (C11 6.5.5p6); gcc and clang
  // answer 1 for both
  __CPROVER_assert(
    __builtin_constant_p(INT_MIN / -1) != 0, "may be 0: INT_MIN / -1");
  __CPROVER_assert(
    __builtin_constant_p(INT_MIN / -1) != 1, "may be 1: INT_MIN / -1");
  __CPROVER_assert(
    __builtin_constant_p(INT_MIN % -1) != 0, "may be 0: INT_MIN % -1");
  __CPROVER_assert(
    __builtin_constant_p(INT_MIN % -1) != 1, "may be 1: INT_MIN % -1");
  // a comparison that the range of the type of the variable decides, which
  // gcc folds (clang does not)
  __CPROVER_assert(
    __builtin_constant_p(uc == 300 ? k++ : 1) != 0,
    "may be 0: uc == 300 ? k++ : 1");
  __CPROVER_assert(
    __builtin_constant_p(uc == 300 ? k++ : 1) != 1,
    "may be 1: uc == 300 ? k++ : 1");
  __CPROVER_assert(
    __builtin_constant_p(b == 2 ? k++ : 1) != 0, "may be 0: b == 2 ? k++ : 1");
  __CPROVER_assert(
    __builtin_constant_p(b == 2 ? k++ : 1) != 1, "may be 1: b == 2 ? k++ : 1");
  // calls of const functions and built-ins, and statement expressions, may be
  // folded
  __CPROVER_assert(
    __builtin_constant_p(__builtin_abs(-3)) != 0,
    "may be 0: __builtin_abs(-3)");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_abs(-3)) != 1,
    "may be 1: __builtin_abs(-3)");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_strlen("abc")) != 0,
    "may be 0: __builtin_strlen(\"abc\")");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_strlen("abc")) != 1,
    "may be 1: __builtin_strlen(\"abc\")");
  __CPROVER_assert(__builtin_constant_p(three()) != 0, "may be 0: three()");
  __CPROVER_assert(__builtin_constant_p(three()) != 1, "may be 1: three()");
  __CPROVER_assert(__builtin_constant_p(({ 3; })) != 0, "may be 0: ({ 3; })");
  __CPROVER_assert(__builtin_constant_p(({ 3; })) != 1, "may be 1: ({ 3; })");
  // a side effect under a condition that a compiler knows: Clang and GCC
  // with optimisation know cj, GCC folds j * 0
  __CPROVER_assert(
    __builtin_constant_p(cj ? 1 : j++) != 0, "may be 0: cj ? 1 : j++");
  __CPROVER_assert(
    __builtin_constant_p(cj ? 1 : j++) != 1, "may be 1: cj ? 1 : j++");
  __CPROVER_assert(__builtin_constant_p(cj || j++) != 0, "may be 0: cj || j++");
  __CPROVER_assert(__builtin_constant_p(cj || j++) != 1, "may be 1: cj || j++");
  __CPROVER_assert(
    __builtin_constant_p(j * 0 ? j++ : 1) != 0, "may be 0: j * 0 ? j++ : 1");
  __CPROVER_assert(
    __builtin_constant_p(j * 0 ? j++ : 1) != 1, "may be 1: j * 0 ? j++ : 1");
  // the size of a variable-length array (clang -O1 and above answer 1 when
  // they know j, gcc answers 0)
  __CPROVER_assert(
    __builtin_constant_p(sizeof(int[j])) != 0, "may be 0: sizeof(int[j])");
  __CPROVER_assert(
    __builtin_constant_p(sizeof(int[j])) != 1, "may be 1: sizeof(int[j])");
  // CBMC does not fold products of complex numbers (compilers answer 1)
  __CPROVER_assert(
    __builtin_constant_p(2.0i * 2.0i) != 0, "may be 0: 2.0i * 2.0i");
  __CPROVER_assert(
    __builtin_constant_p(2.0i * 2.0i) != 1, "may be 1: 2.0i * 2.0i");
  // out-of-range conversions of floating-point values to integers (gcc 15
  // answers 0, other compilers 1)
  __CPROVER_assert(__builtin_constant_p((int)1e10) != 0, "may be 0: (int)1e10");
  __CPROVER_assert(__builtin_constant_p((int)1e10) != 1, "may be 1: (int)1e10");
  __CPROVER_assert(
    __builtin_constant_p((unsigned char)-1.0) != 0,
    "may be 0: (unsigned char)-1.0");
  __CPROVER_assert(
    __builtin_constant_p((unsigned char)-1.0) != 1,
    "may be 1: (unsigned char)-1.0");
#endif

  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
