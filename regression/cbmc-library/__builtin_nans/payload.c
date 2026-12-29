#include <math.h>

double __builtin_nan(const char *);
float __builtin_nanf(const char *);
long double __builtin_nanl(const char *);
double __builtin_nans(const char *);
float __builtin_nansf(const char *);
long double __builtin_nansl(const char *);

// The bit patterns of the NaNs that __builtin_nans, __builtin_nan and nan
// (which GCC evaluates as __builtin_nan for a string literal), and their
// float and long double variants, return for a payload string, as GCC
// computes them (real_nan and encode_ieee_* in gcc/real.cc): the string is
// a number as for strtol, with any sign ignored, whose least significant
// bits are the payload, with the most significant fraction bit forced, and
// the second one set if no other bit is; the empty string selects the
// canonical payload. HPPA, SH-4 and legacy MIPS use the encoding of
// mips_single_format etc.: a NaN with the most significant fraction bit
// set is signalling, and the canonical payload sets all other bits. For
// "abc", GCC does not evaluate the call (nan returns glibc's NAN, and
// __builtin_nans cannot be linked); the models return the canonical NaN.
// A long double of 64 bits has the format of double. The .desc files select
// the architecture with --arch and the encoding with -DARCH_IEEE or
// -DARCH_MIPS, which selects the expected results in E(ieee, mips).
// Compiled with GCC, -DNATIVE and -DARCH_..., this program prints the
// results of the machine it runs on and whether they are the expected ones
// (Clang rejects " -0x123").

#if defined(ARCH_IEEE)
#  define E(ieee, mips) (ieee)
#elif defined(ARCH_MIPS)
#  define E(ieee, mips) (mips)
#else
#  error "no architecture selected"
#endif

#ifdef NATIVE
#  include <stdio.h>
typedef unsigned __int128 bits128;
#  define REPORT(name, ok, bits)                                               \
    printf("%s %s %s\n", name, bits, (ok) ? "as expected" : "UNEXPECTED")
#  define OPERAND volatile
#else
typedef unsigned __CPROVER_bitvector[128] bits128;
#  define REPORT(name, ok, bits) __CPROVER_assert(ok, name)
#  define OPERAND
#endif

union u32
{
  float f;
  unsigned int i;
};
union u64
{
  double d;
  unsigned long long i;
};
// a long double of 64 bits (hppa, sh4, mips, or the OS) or 128 bits
union uld
{
  long double ld;
  unsigned long long i64;
  bits128 i128;
};

static float f_of(unsigned int i)
{
  union u32 u;
  u.i = i;
  return u.f;
}
static double d_of(unsigned long long i)
{
  union u64 u;
  u.i = i;
  return u.d;
}
// the long double with the bits d64 if it has 64 bits, and (hi, lo) if it
// has 128
static long double
ld_of(unsigned long long d64, unsigned long long hi, unsigned long long lo)
{
  union uld u;
  u.i128 = 0;
  if(sizeof(long double) == sizeof(double))
    u.i64 = d64;
  else
    u.i128 = ((bits128)hi << 64) | lo;
  return u.ld;
}

#ifdef NATIVE
static char buffer[64];
#  define HEX32(i) (sprintf(buffer, "%08x", (i)), buffer)
#  define HEX64(i) (sprintf(buffer, "%016llx", (i)), buffer)
#  define HEXLD(u)                                                             \
    (sizeof(long double) == sizeof(double)                                     \
       ? (sprintf(buffer, "%016llx", (u).i64), buffer)                         \
       : (sprintf(                                                             \
            buffer,                                                            \
            "%016llx%016llx",                                                  \
            (unsigned long long)((u).i128 >> 64),                              \
            (unsigned long long)(u).i128),                                     \
          buffer))
#else
#  define HEX32(i) ""
#  define HEX64(i) ""
#  define HEXLD(u) ""
#endif

#define CHECK32(name, r, expected)                                             \
  do                                                                           \
  {                                                                            \
    union u32 r_;                                                              \
    r_.f = (r);                                                                \
    REPORT(name, r_.i == (expected), HEX32(r_.i));                             \
  } while(0)
#define CHECK64(name, r, expected)                                             \
  do                                                                           \
  {                                                                            \
    union u64 r_;                                                              \
    r_.d = (r);                                                                \
    REPORT(name, r_.i == (expected), HEX64(r_.i));                             \
  } while(0)
#define CHECKLD(name, r, expected)                                             \
  do                                                                           \
  {                                                                            \
    union uld r_, e_;                                                          \
    r_.i128 = 0;                                                               \
    e_.i128 = 0;                                                               \
    r_.ld = (r);                                                               \
    e_.ld = (expected);                                                        \
    REPORT(                                                                    \
      name,                                                                    \
      sizeof(long double) == sizeof(double) ? r_.i64 == e_.i64                 \
                                            : r_.i128 == e_.i128,              \
      HEXLD(r_));                                                              \
  } while(0)

int main(void)
{
  CHECK64(
    "__builtin_nans_empty",
    __builtin_nans(""),
    E(0x7FF4000000000000ull, 0x7FFFFFFFFFFFFFFFull));
  CHECK64(
    "__builtin_nan_empty",
    __builtin_nan(""),
    E(0x7FF8000000000000ull, 0x7FF7FFFFFFFFFFFFull));
  CHECK64(
    "nan_empty", nan(""), E(0x7FF8000000000000ull, 0x7FF7FFFFFFFFFFFFull));
  CHECK32(
    "__builtin_nansf_empty", __builtin_nansf(""), E(0x7FA00000u, 0x7FFFFFFFu));
  CHECK32(
    "__builtin_nanf_empty", __builtin_nanf(""), E(0x7FC00000u, 0x7FBFFFFFu));
  CHECK32("nanf_empty", nanf(""), E(0x7FC00000u, 0x7FBFFFFFu));
  CHECKLD(
    "__builtin_nansl_empty",
    __builtin_nansl(""),
    E(ld_of(
        0x7FF4000000000000ull, 0x7FFF400000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FFFFFFFFFFFFFFFull, 0x7FFFFFFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull)));
  CHECKLD(
    "__builtin_nanl_empty",
    __builtin_nanl(""),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FF7FFFFFFFFFFFFull, 0x7FFF7FFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull)));
  CHECKLD(
    "nanl_empty",
    nanl(""),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FF7FFFFFFFFFFFFull, 0x7FFF7FFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull)));
  CHECK64(
    "__builtin_nans_0",
    __builtin_nans("0"),
    E(0x7FF4000000000000ull, 0x7FF8000000000000ull));
  CHECK64(
    "__builtin_nan_0",
    __builtin_nan("0"),
    E(0x7FF8000000000000ull, 0x7FF4000000000000ull));
  CHECK64("nan_0", nan("0"), E(0x7FF8000000000000ull, 0x7FF4000000000000ull));
  CHECK32(
    "__builtin_nansf_0", __builtin_nansf("0"), E(0x7FA00000u, 0x7FC00000u));
  CHECK32("__builtin_nanf_0", __builtin_nanf("0"), E(0x7FC00000u, 0x7FA00000u));
  CHECK32("nanf_0", nanf("0"), E(0x7FC00000u, 0x7FA00000u));
  CHECKLD(
    "__builtin_nansl_0",
    __builtin_nansl("0"),
    E(ld_of(
        0x7FF4000000000000ull, 0x7FFF400000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull)));
  CHECKLD(
    "__builtin_nanl_0",
    __builtin_nanl("0"),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FF4000000000000ull, 0x7FFF400000000000ull, 0x0000000000000000ull)));
  CHECKLD(
    "nanl_0",
    nanl("0"),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FF4000000000000ull, 0x7FFF400000000000ull, 0x0000000000000000ull)));
  CHECK64(
    "__builtin_nans_0x123",
    __builtin_nans("0x123"),
    E(0x7FF0000000000123ull, 0x7FF8000000000123ull));
  CHECK64(
    "__builtin_nan_0x123",
    __builtin_nan("0x123"),
    E(0x7FF8000000000123ull, 0x7FF0000000000123ull));
  CHECK64(
    "nan_0x123", nan("0x123"), E(0x7FF8000000000123ull, 0x7FF0000000000123ull));
  CHECK32(
    "__builtin_nansf_0x123",
    __builtin_nansf("0x123"),
    E(0x7F800123u, 0x7FC00123u));
  CHECK32(
    "__builtin_nanf_0x123",
    __builtin_nanf("0x123"),
    E(0x7FC00123u, 0x7F800123u));
  CHECK32("nanf_0x123", nanf("0x123"), E(0x7FC00123u, 0x7F800123u));
  CHECKLD(
    "__builtin_nansl_0x123",
    __builtin_nansl("0x123"),
    E(ld_of(
        0x7FF0000000000123ull, 0x7FFF000000000000ull, 0x0000000000000123ull),
      ld_of(
        0x7FF8000000000123ull, 0x7FFF800000000000ull, 0x0000000000000123ull)));
  CHECKLD(
    "__builtin_nanl_0x123",
    __builtin_nanl("0x123"),
    E(ld_of(
        0x7FF8000000000123ull, 0x7FFF800000000000ull, 0x0000000000000123ull),
      ld_of(
        0x7FF0000000000123ull, 0x7FFF000000000000ull, 0x0000000000000123ull)));
  CHECKLD(
    "nanl_0x123",
    nanl("0x123"),
    E(ld_of(
        0x7FF8000000000123ull, 0x7FFF800000000000ull, 0x0000000000000123ull),
      ld_of(
        0x7FF0000000000123ull, 0x7FFF000000000000ull, 0x0000000000000123ull)));
  CHECK64(
    "__builtin_nans_123",
    __builtin_nans("123"),
    E(0x7FF000000000007Bull, 0x7FF800000000007Bull));
  CHECK64(
    "__builtin_nan_123",
    __builtin_nan("123"),
    E(0x7FF800000000007Bull, 0x7FF000000000007Bull));
  CHECK64(
    "nan_123", nan("123"), E(0x7FF800000000007Bull, 0x7FF000000000007Bull));
  CHECK32(
    "__builtin_nansf_123", __builtin_nansf("123"), E(0x7F80007Bu, 0x7FC0007Bu));
  CHECK32(
    "__builtin_nanf_123", __builtin_nanf("123"), E(0x7FC0007Bu, 0x7F80007Bu));
  CHECK32("nanf_123", nanf("123"), E(0x7FC0007Bu, 0x7F80007Bu));
  CHECKLD(
    "__builtin_nansl_123",
    __builtin_nansl("123"),
    E(ld_of(
        0x7FF000000000007Bull, 0x7FFF000000000000ull, 0x000000000000007Bull),
      ld_of(
        0x7FF800000000007Bull, 0x7FFF800000000000ull, 0x000000000000007Bull)));
  CHECKLD(
    "__builtin_nanl_123",
    __builtin_nanl("123"),
    E(ld_of(
        0x7FF800000000007Bull, 0x7FFF800000000000ull, 0x000000000000007Bull),
      ld_of(
        0x7FF000000000007Bull, 0x7FFF000000000000ull, 0x000000000000007Bull)));
  CHECKLD(
    "nanl_123",
    nanl("123"),
    E(ld_of(
        0x7FF800000000007Bull, 0x7FFF800000000000ull, 0x000000000000007Bull),
      ld_of(
        0x7FF000000000007Bull, 0x7FFF000000000000ull, 0x000000000000007Bull)));
  CHECK64(
    "__builtin_nans_0123",
    __builtin_nans("0123"),
    E(0x7FF0000000000053ull, 0x7FF8000000000053ull));
  CHECK64(
    "__builtin_nan_0123",
    __builtin_nan("0123"),
    E(0x7FF8000000000053ull, 0x7FF0000000000053ull));
  CHECK64(
    "nan_0123", nan("0123"), E(0x7FF8000000000053ull, 0x7FF0000000000053ull));
  CHECK32(
    "__builtin_nansf_0123",
    __builtin_nansf("0123"),
    E(0x7F800053u, 0x7FC00053u));
  CHECK32(
    "__builtin_nanf_0123", __builtin_nanf("0123"), E(0x7FC00053u, 0x7F800053u));
  CHECK32("nanf_0123", nanf("0123"), E(0x7FC00053u, 0x7F800053u));
  CHECKLD(
    "__builtin_nansl_0123",
    __builtin_nansl("0123"),
    E(ld_of(
        0x7FF0000000000053ull, 0x7FFF000000000000ull, 0x0000000000000053ull),
      ld_of(
        0x7FF8000000000053ull, 0x7FFF800000000000ull, 0x0000000000000053ull)));
  CHECKLD(
    "__builtin_nanl_0123",
    __builtin_nanl("0123"),
    E(ld_of(
        0x7FF8000000000053ull, 0x7FFF800000000000ull, 0x0000000000000053ull),
      ld_of(
        0x7FF0000000000053ull, 0x7FFF000000000000ull, 0x0000000000000053ull)));
  CHECKLD(
    "nanl_0123",
    nanl("0123"),
    E(ld_of(
        0x7FF8000000000053ull, 0x7FFF800000000000ull, 0x0000000000000053ull),
      ld_of(
        0x7FF0000000000053ull, 0x7FFF000000000000ull, 0x0000000000000053ull)));
  CHECK64(
    "__builtin_nans__m0x123",
    __builtin_nans(" -0x123"),
    E(0x7FF0000000000123ull, 0x7FF8000000000123ull));
  CHECK64(
    "__builtin_nan__m0x123",
    __builtin_nan(" -0x123"),
    E(0x7FF8000000000123ull, 0x7FF0000000000123ull));
  CHECK64(
    "nan__m0x123",
    nan(" -0x123"),
    E(0x7FF8000000000123ull, 0x7FF0000000000123ull));
  CHECK32(
    "__builtin_nansf__m0x123",
    __builtin_nansf(" -0x123"),
    E(0x7F800123u, 0x7FC00123u));
  CHECK32(
    "__builtin_nanf__m0x123",
    __builtin_nanf(" -0x123"),
    E(0x7FC00123u, 0x7F800123u));
  CHECK32("nanf__m0x123", nanf(" -0x123"), E(0x7FC00123u, 0x7F800123u));
  CHECKLD(
    "__builtin_nansl__m0x123",
    __builtin_nansl(" -0x123"),
    E(ld_of(
        0x7FF0000000000123ull, 0x7FFF000000000000ull, 0x0000000000000123ull),
      ld_of(
        0x7FF8000000000123ull, 0x7FFF800000000000ull, 0x0000000000000123ull)));
  CHECKLD(
    "__builtin_nanl__m0x123",
    __builtin_nanl(" -0x123"),
    E(ld_of(
        0x7FF8000000000123ull, 0x7FFF800000000000ull, 0x0000000000000123ull),
      ld_of(
        0x7FF0000000000123ull, 0x7FFF000000000000ull, 0x0000000000000123ull)));
  CHECKLD(
    "nanl__m0x123",
    nanl(" -0x123"),
    E(ld_of(
        0x7FF8000000000123ull, 0x7FFF800000000000ull, 0x0000000000000123ull),
      ld_of(
        0x7FF0000000000123ull, 0x7FFF000000000000ull, 0x0000000000000123ull)));
  CHECK64(
    "__builtin_nans_0x8000000000000",
    __builtin_nans("0x8000000000000"),
    E(0x7FF4000000000000ull, 0x7FF8000000000000ull));
  CHECK64(
    "__builtin_nan_0x8000000000000",
    __builtin_nan("0x8000000000000"),
    E(0x7FF8000000000000ull, 0x7FF4000000000000ull));
  CHECK64(
    "nan_0x8000000000000",
    nan("0x8000000000000"),
    E(0x7FF8000000000000ull, 0x7FF4000000000000ull));
  CHECK32(
    "__builtin_nansf_0x8000000000000",
    __builtin_nansf("0x8000000000000"),
    E(0x7FA00000u, 0x7FC00000u));
  CHECK32(
    "__builtin_nanf_0x8000000000000",
    __builtin_nanf("0x8000000000000"),
    E(0x7FC00000u, 0x7FA00000u));
  CHECK32(
    "nanf_0x8000000000000",
    nanf("0x8000000000000"),
    E(0x7FC00000u, 0x7FA00000u));
  CHECKLD(
    "__builtin_nansl_0x8000000000000",
    __builtin_nansl("0x8000000000000"),
    E(ld_of(
        0x7FF4000000000000ull, 0x7FFF000000000000ull, 0x0008000000000000ull),
      ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0008000000000000ull)));
  CHECKLD(
    "__builtin_nanl_0x8000000000000",
    __builtin_nanl("0x8000000000000"),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0008000000000000ull),
      ld_of(
        0x7FF4000000000000ull, 0x7FFF000000000000ull, 0x0008000000000000ull)));
  CHECKLD(
    "nanl_0x8000000000000",
    nanl("0x8000000000000"),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0008000000000000ull),
      ld_of(
        0x7FF4000000000000ull, 0x7FFF000000000000ull, 0x0008000000000000ull)));
  CHECK64(
    "__builtin_nans_0x1ffffffffffffffffffff",
    __builtin_nans("0x1ffffffffffffffffffff"),
    E(0x7FF7FFFFFFFFFFFFull, 0x7FFFFFFFFFFFFFFFull));
  CHECK64(
    "__builtin_nan_0x1ffffffffffffffffffff",
    __builtin_nan("0x1ffffffffffffffffffff"),
    E(0x7FFFFFFFFFFFFFFFull, 0x7FF7FFFFFFFFFFFFull));
  CHECK64(
    "nan_0x1ffffffffffffffffffff",
    nan("0x1ffffffffffffffffffff"),
    E(0x7FFFFFFFFFFFFFFFull, 0x7FF7FFFFFFFFFFFFull));
  CHECK32(
    "__builtin_nansf_0x1ffffffffffffffffffff",
    __builtin_nansf("0x1ffffffffffffffffffff"),
    E(0x7FBFFFFFu, 0x7FFFFFFFu));
  CHECK32(
    "__builtin_nanf_0x1ffffffffffffffffffff",
    __builtin_nanf("0x1ffffffffffffffffffff"),
    E(0x7FFFFFFFu, 0x7FBFFFFFu));
  CHECK32(
    "nanf_0x1ffffffffffffffffffff",
    nanf("0x1ffffffffffffffffffff"),
    E(0x7FFFFFFFu, 0x7FBFFFFFu));
  CHECKLD(
    "__builtin_nansl_0x1ffffffffffffffffffff",
    __builtin_nansl("0x1ffffffffffffffffffff"),
    E(ld_of(
        0x7FF7FFFFFFFFFFFFull, 0x7FFF00000001FFFFull, 0xFFFFFFFFFFFFFFFFull),
      ld_of(
        0x7FFFFFFFFFFFFFFFull, 0x7FFF80000001FFFFull, 0xFFFFFFFFFFFFFFFFull)));
  CHECKLD(
    "__builtin_nanl_0x1ffffffffffffffffffff",
    __builtin_nanl("0x1ffffffffffffffffffff"),
    E(ld_of(
        0x7FFFFFFFFFFFFFFFull, 0x7FFF80000001FFFFull, 0xFFFFFFFFFFFFFFFFull),
      ld_of(
        0x7FF7FFFFFFFFFFFFull, 0x7FFF00000001FFFFull, 0xFFFFFFFFFFFFFFFFull)));
  CHECKLD(
    "nanl_0x1ffffffffffffffffffff",
    nanl("0x1ffffffffffffffffffff"),
    E(ld_of(
        0x7FFFFFFFFFFFFFFFull, 0x7FFF80000001FFFFull, 0xFFFFFFFFFFFFFFFFull),
      ld_of(
        0x7FF7FFFFFFFFFFFFull, 0x7FFF00000001FFFFull, 0xFFFFFFFFFFFFFFFFull)));
#ifndef NATIVE
  CHECK64(
    "__builtin_nans_abc",
    __builtin_nans("abc"),
    E(0x7FF4000000000000ull, 0x7FFFFFFFFFFFFFFFull));
  CHECK64(
    "__builtin_nan_abc",
    __builtin_nan("abc"),
    E(0x7FF8000000000000ull, 0x7FF7FFFFFFFFFFFFull));
  CHECK64(
    "nan_abc", nan("abc"), E(0x7FF8000000000000ull, 0x7FF7FFFFFFFFFFFFull));
  CHECK32(
    "__builtin_nansf_abc", __builtin_nansf("abc"), E(0x7FA00000u, 0x7FFFFFFFu));
  CHECK32(
    "__builtin_nanf_abc", __builtin_nanf("abc"), E(0x7FC00000u, 0x7FBFFFFFu));
  CHECK32("nanf_abc", nanf("abc"), E(0x7FC00000u, 0x7FBFFFFFu));
  CHECKLD(
    "__builtin_nansl_abc",
    __builtin_nansl("abc"),
    E(ld_of(
        0x7FF4000000000000ull, 0x7FFF400000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FFFFFFFFFFFFFFFull, 0x7FFFFFFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull)));
  CHECKLD(
    "__builtin_nanl_abc",
    __builtin_nanl("abc"),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FF7FFFFFFFFFFFFull, 0x7FFF7FFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull)));
  CHECKLD(
    "nanl_abc",
    nanl("abc"),
    E(ld_of(
        0x7FF8000000000000ull, 0x7FFF800000000000ull, 0x0000000000000000ull),
      ld_of(
        0x7FF7FFFFFFFFFFFFull, 0x7FFF7FFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull)));
#endif
  return 0;
}
