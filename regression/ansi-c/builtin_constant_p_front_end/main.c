#include <limits.h>

// In constant expressions (here: static assertions) __builtin_constant_p
// gives the answer of GCC's or of Clang's front end, which CBMC models after
// gcc-13 and clang-18 without optimisation (gcc-13 and clang-18 accept this
// file).  Other versions differ: clang 14 to 16 answer 0 for carr[1], and
// clang 21 answers 1 for (int[]){1, 2}[1].  Outside constant expressions CBMC
// gives either answer wherever compilers differ: see
// regression/cbmc/builtin_constant_p_answers.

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

int main(int argc, char **argv)
{
  int j = argc;
  const int cj = 3;
  const int ck = argc;
  const volatile int cvj = 3;
  static const int lscj = 6;
  int arr[3] = {1, 2, 3};
  const int carr[3] = {1, 2, 3};

  // the same with both compilers
  _Static_assert(__builtin_constant_p(1 + 1), "1 + 1");
  _Static_assert(__builtin_constant_p(1 - 1), "1 - 1");
  _Static_assert(__builtin_constant_p(-7), "-7");
  _Static_assert(__builtin_constant_p(5 * 0), "5 * 0");
  _Static_assert(__builtin_constant_p(6 / 2), "6 / 2");
  _Static_assert(__builtin_constant_p(7 % 3), "7 % 3");
  _Static_assert(__builtin_constant_p(0 << 3), "0 << 3");
  _Static_assert(__builtin_constant_p(16 >> 2), "16 >> 2");
  _Static_assert(__builtin_constant_p(1.0 / 3.0), "1.0 / 3.0");
  _Static_assert(__builtin_constant_p(1.0 + 2.0i), "1.0 + 2.0i");
  _Static_assert(
    __builtin_constant_p(__builtin_nan("") + 1), "__builtin_nan(\"\") + 1");
  _Static_assert(
    __builtin_constant_p(__builtin_nan("") == 1.0),
    "__builtin_nan(\"\") == 1.0");
  _Static_assert(
    __builtin_constant_p(__builtin_inf() + 1), "__builtin_inf() + 1");
  _Static_assert(__builtin_constant_p((float)1e300), "(float)1e300");
  _Static_assert(
    __builtin_constant_p(0 ? 1.0 / 0.0 : 1.0), "0 ? 1.0 / 0.0 : 1.0");
  _Static_assert(__builtin_constant_p(0 && "abc"[1]), "0 && \"abc\"[1]");
  _Static_assert(!__builtin_constant_p(1 / 0), "1 / 0");
  _Static_assert(!__builtin_constant_p(1 % 0), "1 % 0");
  _Static_assert(!__builtin_constant_p(1u / 0u), "1u / 0u");
  _Static_assert(!__builtin_constant_p((j, 1)), "(j, 1)");
  _Static_assert(__builtin_constant_p(1 ? 1 : j), "1 ? 1 : j");
  _Static_assert(!__builtin_constant_p(0 || j), "0 || j");
  _Static_assert(__builtin_constant_p(1 << 40), "1 << 40");
  _Static_assert(__builtin_constant_p(INT_MAX + 1), "INT_MAX + 1");
  _Static_assert(__builtin_constant_p(1.0 + 2.0), "1.0 + 2.0");
  _Static_assert(__builtin_constant_p(1.0f), "1.0f");
  _Static_assert(!__builtin_constant_p("abc" + 1), "\"abc\" + 1");
  _Static_assert(__builtin_constant_p("abc"), "\"abc\"");
  _Static_assert(__builtin_constant_p(sizeof(j)), "sizeof(j)");
  _Static_assert(!__builtin_constant_p(&sv), "&sv");
  _Static_assert(!__builtin_constant_p(&sv + 1), "&sv + 1");
  _Static_assert(!__builtin_constant_p((long)&sv), "(long)&sv");
  _Static_assert(__builtin_constant_p(&sv == &sv), "&sv == &sv");
  _Static_assert(!__builtin_constant_p(main), "main");
  _Static_assert(__builtin_constant_p(0 && j), "0 && j");
  _Static_assert(__builtin_constant_p(1 || j), "1 || j");
  _Static_assert(!__builtin_constant_p(1 && j), "1 && j");
  _Static_assert(__builtin_constant_p(0 ? j : 1), "0 ? j : 1");
  _Static_assert(!__builtin_constant_p(1 ? j : 0), "1 ? j : 0");
  _Static_assert(__builtin_constant_p(-1 >> 1), "-1 >> 1");
  _Static_assert(__builtin_constant_p(E1), "E1");
  _Static_assert(!__builtin_constant_p(wv), "wv");
  _Static_assert(__builtin_constant_p((char)300), "(char)300");
  _Static_assert(__builtin_constant_p(1 < 2.0), "1 < 2.0");
  _Static_assert(__builtin_constant_p(!0), "!0");
  _Static_assert(__builtin_constant_p(~0), "~0");
  _Static_assert(__builtin_constant_p(-INT_MIN), "-INT_MIN");
  _Static_assert(__builtin_constant_p((void *)0), "(void *)0");
  _Static_assert(__builtin_constant_p((int *)0 + 1), "(int *)0 + 1");
  _Static_assert(!__builtin_constant_p(j++), "j++");
  _Static_assert(
    __builtin_constant_p(__builtin_constant_p(j)), "__builtin_constant_p(j)");
  _Static_assert(!__builtin_constant_p((struct W){1}), "(struct W){1}");
  _Static_assert(!__builtin_constant_p(0 * j++), "0 * j++");
  _Static_assert(!__builtin_constant_p(sizeof(int[j])), "sizeof(int[j])");
  _Static_assert(__builtin_constant_p(__builtin_inff()), "__builtin_inff()");
  _Static_assert(
    __builtin_constant_p(__builtin_nan("")), "__builtin_nan(\"\")");
  _Static_assert(__builtin_constant_p((void *)"abc"), "(void *)\"abc\"");
  _Static_assert(__builtin_constant_p("abc" + 0), "\"abc\" + 0");
  _Static_assert(__builtin_constant_p(&"abc"[0]), "&\"abc\"[0]");
  _Static_assert(!__builtin_constant_p(gj), "gj");
  _Static_assert(!__builtin_constant_p(ck), "ck");
  _Static_assert(!__builtin_constant_p(cvj), "cvj");
  _Static_assert(!__builtin_constant_p(arr[1]), "arr[1]");
  _Static_assert(!__builtin_constant_p((j++, 1)), "(j++, 1)");
  _Static_assert(__builtin_constant_p(0 && j++), "0 && j++");
  _Static_assert(__builtin_constant_p(1 ? 2 : j++), "1 ? 2 : j++");
  _Static_assert(__builtin_constant_p(+3), "+3");
  _Static_assert(__builtin_constant_p((float)3), "(float)3");
  _Static_assert(__builtin_constant_p((_Bool)5), "(_Bool)5");
  _Static_assert(__builtin_constant_p(sizeof(j++)), "sizeof(j++)");
  _Static_assert(__builtin_constant_p(_Alignof(int)), "_Alignof(int)");
  _Static_assert(__builtin_constant_p(L"ab"), "L\"ab\"");
  _Static_assert(__builtin_constant_p(u8"x"), "u8\"x\"");
  _Static_assert(!__builtin_constant_p(&scj), "&scj");
  _Static_assert(__builtin_constant_p(&scj == &scj), "&scj == &scj");
  _Static_assert(
    __builtin_constant_p(&arr[1] == &arr[1]), "&arr[1] == &arr[1]");
  _Static_assert(__builtin_constant_p(&arr[1] - &arr[0]), "&arr[1] - &arr[0]");
  _Static_assert(__builtin_constant_p((long)(int *)0), "(long)(int *)0");
  _Static_assert(__builtin_constant_p((char *)0 + 3), "(char *)0 + 3");
  // __func__ names a const-qualified array, not a string literal
  _Static_assert(!__builtin_constant_p(__func__), "__func__");
  _Static_assert(!__builtin_constant_p(__FUNCTION__), "__FUNCTION__");
  _Static_assert(
    !__builtin_constant_p(__PRETTY_FUNCTION__), "__PRETTY_FUNCTION__");
  _Static_assert(!__builtin_constant_p(__func__ + 0), "__func__ + 0");
  // conversions of a string literal that keep its address, and those that
  // do not
  _Static_assert(__builtin_constant_p((long)"abc"), "(long)\"abc\"");
  _Static_assert(__builtin_constant_p((int *)"abc"), "(int *)\"abc\"");
  _Static_assert(__builtin_constant_p((_Bool) "abc"), "(_Bool)\"abc\"");
  _Static_assert(
    __builtin_constant_p((int *)(long)"abc"), "(int *)(long)\"abc\"");
  _Static_assert(!__builtin_constant_p((char)"abc"), "(char)\"abc\"");
  _Static_assert(!__builtin_constant_p((short)"abc"), "(short)\"abc\"");
  _Static_assert(
    !__builtin_constant_p((double)(long)"abc"), "(double)(long)\"abc\"");
  _Static_assert(
    !__builtin_constant_p((int *)(char)"abc"), "(int *)(char)\"abc\"");
  // __builtin_nan folds an empty or a numeric payload only
  _Static_assert(
    __builtin_constant_p(__builtin_nan("0x7")), "__builtin_nan(\"0x7\")");
  _Static_assert(
    __builtin_constant_p(__builtin_nan("12")), "__builtin_nan(\"12\")");
  _Static_assert(
    __builtin_constant_p(__builtin_nanf("017")), "__builtin_nanf(\"017\")");
  _Static_assert(
    !__builtin_constant_p(__builtin_nan("abc")), "__builtin_nan(\"abc\")");
  _Static_assert(
    !__builtin_constant_p(__builtin_nanf("1x")), "__builtin_nanf(\"1x\")");

  // Clang evaluates the values of const-qualified objects and string
  // literals, and compares the addresses of distinct objects, but applies no
  // algebraic identities (in GCC mode see builtin_constant_p_gcc_folding)
#ifdef __clang__
  _Static_assert(__builtin_constant_p((1, 2)), "(1, 2)");
  _Static_assert(__builtin_constant_p("abc"[1]), "\"abc\"[1]");
  _Static_assert(!__builtin_constant_p(j * 0), "j * 0");
  _Static_assert(!__builtin_constant_p(j - j), "j - j");
  _Static_assert(!__builtin_constant_p(j & 0), "j & 0");
  _Static_assert(!__builtin_constant_p(j ? 1 : 1), "j ? 1 : 1");
  _Static_assert(!__builtin_constant_p(j + 1 > j), "j + 1 > j");
  _Static_assert(!__builtin_constant_p((j | 1) != 0), "(j | 1) != 0");
  _Static_assert(__builtin_constant_p(&sv != &gj), "&sv != &gj");
  _Static_assert(__builtin_constant_p(cj), "cj");
  _Static_assert(__builtin_constant_p(cj + 1), "cj + 1");
  _Static_assert(__builtin_constant_p((struct W){1}.x), "(struct W){1}.x");
  _Static_assert(__builtin_constant_p(1.0 / 0.0), "1.0 / 0.0");
  _Static_assert(__builtin_constant_p(0.0 / 0.0), "0.0 / 0.0");
  _Static_assert(
    __builtin_constant_p(__builtin_inf() - __builtin_inf()),
    "__builtin_inf() - __builtin_inf()");
  _Static_assert(__builtin_constant_p(1e308 * 10), "1e308 * 10");
  _Static_assert(
    __builtin_constant_p(__builtin_nan("") < 1.0), "__builtin_nan(\"\") < 1.0");
  _Static_assert(__builtin_constant_p((int){3}), "(int){3}");
  _Static_assert(__builtin_constant_p(*"abc"), "*\"abc\"");
  _Static_assert(__builtin_constant_p(scj), "scj");
  _Static_assert(__builtin_constant_p(gcj), "gcj");
  _Static_assert(__builtin_constant_p(lscj), "lscj");
  _Static_assert(__builtin_constant_p(carr[1]), "carr[1]");
  _Static_assert(__builtin_constant_p(L"ab"[1]), "L\"ab\"[1]");
  _Static_assert(__builtin_constant_p(__func__[0]), "__func__[0]");
#else
  // GCC folds with algebraic identities, but uses neither the values of
  // const-qualified objects nor the characters of string literals, and does
  // not fold the floating-point operations that raise an exception
  _Static_assert(!__builtin_constant_p((1, 2)), "(1, 2)");
  _Static_assert(!__builtin_constant_p((int[]){1, 2}[1]), "(int[]){1, 2}[1]");
  _Static_assert(!__builtin_constant_p("abc"[1]), "\"abc\"[1]");
  _Static_assert(__builtin_constant_p(j * 0), "j * 0");
  _Static_assert(__builtin_constant_p(j - j), "j - j");
  _Static_assert(__builtin_constant_p(j & 0), "j & 0");
  _Static_assert(__builtin_constant_p(j ? 1 : 1), "j ? 1 : 1");
  _Static_assert(!__builtin_constant_p(cj), "cj");
  _Static_assert(!__builtin_constant_p(cj + 1), "cj + 1");
  _Static_assert(!__builtin_constant_p((struct W){1}.x), "(struct W){1}.x");
  _Static_assert(!__builtin_constant_p(1.0 / 0.0), "1.0 / 0.0");
  _Static_assert(!__builtin_constant_p(0.0 / 0.0), "0.0 / 0.0");
  _Static_assert(
    !__builtin_constant_p(__builtin_inf() - __builtin_inf()),
    "__builtin_inf() - __builtin_inf()");
  _Static_assert(!__builtin_constant_p(1e308 * 10), "1e308 * 10");
  _Static_assert(
    !__builtin_constant_p(__builtin_nan("") < 1.0),
    "__builtin_nan(\"\") < 1.0");
  _Static_assert(!__builtin_constant_p((int){3}), "(int){3}");
  _Static_assert(!__builtin_constant_p(*"abc"), "*\"abc\"");
  _Static_assert(!__builtin_constant_p(scj), "scj");
  _Static_assert(!__builtin_constant_p(gcj), "gcj");
  _Static_assert(!__builtin_constant_p(lscj), "lscj");
  _Static_assert(!__builtin_constant_p(carr[1]), "carr[1]");
  _Static_assert(!__builtin_constant_p(L"ab"[1]), "L\"ab\"[1]");
  _Static_assert(!__builtin_constant_p(__func__[0]), "__func__[0]");
#endif
  return 0;
}
