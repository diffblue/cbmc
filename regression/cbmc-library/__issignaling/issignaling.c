#include <math.h>

int __issignaling(double);
int __issignalingf(float);
int __issignalingl(long double);
double __builtin_nans(const char *);
float __builtin_nansf(const char *);
long double __builtin_nansl(const char *);
float __builtin_nanf(const char *);

// glibc's issignaling (__issignaling, __issignalingf and __issignalingl): a
// NaN is signalling if its most significant fraction bit is clear, or, on
// HPPA and legacy MIPS (HIGH_ORDER_BIT_IS_SET_FOR_SNAN), set. glibc does not
// set HIGH_ORDER_BIT_IS_SET_FOR_SNAN for SH-4, although GCC and the hardware
// use the encoding of HPPA there, so that it takes GCC's NAN to be
// signalling, and GCC's SNAN to be quiet. q denotes a quiet and s a
// signalling NaN in the IEEE 754-2008 encoding. The .desc files select the
// architecture with --arch and -DARCH_..., which selects the expected
// results in E(...) (in the order arm64, hppa, mips, sh4). Compiled with
// -DNATIVE and -DARCH_..., this program prints the results of the machine
// it runs on and whether they are the expected ones.

#if defined(ARCH_ARM64)
#  define E(arm64, hppa, mips, sh4) (arm64)
#elif defined(ARCH_HPPA)
#  define E(arm64, hppa, mips, sh4) (hppa)
#elif defined(ARCH_MIPS)
#  define E(arm64, hppa, mips, sh4) (mips)
#elif defined(ARCH_SH4)
#  define E(arm64, hppa, mips, sh4) (sh4)
#else
#  error "no architecture selected"
#endif

#ifdef NATIVE
#  include <stdio.h>
typedef unsigned __int128 bits128;
#  define REPORT(name, ok, bits)                                               \
    printf("%s%s %s\n", name, bits, (ok) ? "as expected" : "UNEXPECTED")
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
  REPORT(
    "__issignaling_qa",
    __issignaling(d_of(0x7FF8000000000001ull)) == E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignaling_qb",
    __issignaling(d_of(0xFFF8000000000002ull)) == E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignaling_sa",
    __issignaling(d_of(0x7FF0000000000003ull)) == E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignaling_sb",
    __issignaling(d_of(0xFFF0000000000004ull)) == E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignaling_ieee_canonical",
    __issignaling(d_of(0x7FF8000000000000ull)) == E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignaling_mips_canonical",
    __issignaling(d_of(0x7FF7FFFFFFFFFFFFull)) == E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignaling_all_ones",
    __issignaling(d_of(0x7FFFFFFFFFFFFFFFull)) == E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignaling_inf",
    __issignaling(d_of(0x7FF0000000000000ull)) == E(0, 0, 0, 0),
    "");
  REPORT(
    "__issignaling_minus_inf",
    __issignaling(d_of(0xFFF0000000000000ull)) == E(0, 0, 0, 0),
    "");
  REPORT(
    "__issignaling_one",
    __issignaling(d_of(0x3FF0000000000000ull)) == E(0, 0, 0, 0),
    "");
  REPORT(
    "__issignaling_zero",
    __issignaling(d_of(0x0000000000000000ull)) == E(0, 0, 0, 0),
    "");
  REPORT(
    "__issignalingf_qa",
    __issignalingf(f_of(0x7FC00001u)) == E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignalingf_sa",
    __issignalingf(f_of(0x7F800003u)) == E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignalingf_ieee_canonical",
    __issignalingf(f_of(0x7FC00000u)) == E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignalingf_mips_canonical",
    __issignalingf(f_of(0x7FBFFFFFu)) == E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignalingf_all_ones",
    __issignalingf(f_of(0x7FFFFFFFu)) == E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignalingf_inf",
    __issignalingf(f_of(0x7F800000u)) == E(0, 0, 0, 0),
    "");
  REPORT(
    "__issignalingf_lowest",
    __issignalingf(f_of(0x7F800001u)) == E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignalingf_one",
    __issignalingf(f_of(0x3F800000u)) == E(0, 0, 0, 0),
    "");
  REPORT(
    "__issignalingl_qa",
    __issignalingl(ld_of(
      0x7FF8000000000001ull, 0x7FFF800000000000ull, 0x0000000000000001ull)) ==
      E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignalingl_sa",
    __issignalingl(ld_of(
      0x7FF0000000000003ull, 0x7FFF000000000000ull, 0x0000000000000003ull)) ==
      E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignalingl_qb",
    __issignalingl(ld_of(
      0xFFF8000000000002ull, 0xFFFF800000000000ull, 0x0000000000000002ull)) ==
      E(0, 1, 1, 0),
    "");
  REPORT(
    "__issignalingl_sb",
    __issignalingl(ld_of(
      0xFFF0000000000004ull, 0xFFFF000000000000ull, 0x0000000000000004ull)) ==
      E(1, 0, 0, 1),
    "");
  REPORT(
    "__issignalingl_inf",
    __issignalingl(ld_of(
      0x7FF0000000000000ull, 0x7FFF000000000000ull, 0x0000000000000000ull)) ==
      E(0, 0, 0, 0),
    "");
  REPORT(
    "__issignalingl_one",
    __issignalingl(ld_of(
      0x3FF0000000000000ull, 0x3FFF000000000000ull, 0x0000000000000000ull)) ==
      E(0, 0, 0, 0),
    "");
  REPORT("SNAN", __issignaling(__builtin_nans("")) == E(1, 1, 1, 0), "");
  REPORT("SNANF", __issignalingf(__builtin_nansf("")) == E(1, 1, 1, 0), "");
  REPORT("SNANL", __issignalingl(__builtin_nansl("")) == E(1, 1, 1, 0), "");
  REPORT("NAN", __issignalingf(__builtin_nanf("")) == E(0, 0, 0, 1), "");
  return 0;
}
