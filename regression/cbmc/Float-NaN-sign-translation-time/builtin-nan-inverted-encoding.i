// __builtin_nan, __builtin_nanf, __builtin_nanl and __builtin_nans of a
// string literal on HPPA, SH-4 and legacy MIPS, where a NaN whose most
// significant fraction bit is set is signalling. GCC uses this encoding for
// these targets (real_nan, and mips_single_format and the like, in
// gcc/real.cc): it clears the most significant fraction bit in a quiet NaN
// and sets it in a signalling one, and the empty string selects its
// canonical NaN, whose other fraction bits are all set. Clang
// (TryEvaluateBuiltinNaN in clang/lib/AST/ExprConstant.cpp) gives
// __builtin_nan for legacy MIPS the bits of __builtin_nans with the encoding
// of IEEE 754-2008, and the other way round, and computes with the latter.
// The assertions name the bits that they check. This file is preprocessed
// (.i) so that the --os option of each test selects the compiler flavour on
// any host.

union double_bits
{
  double d;
  unsigned long long u;
};

union float_bits
{
  float f;
  unsigned u;
};

// a long double of 64 bits (HPPA, SH-4) or 128 bits (MIPS64)
union long_double_bits
{
  long double l;
  unsigned long long u64;
  unsigned __CPROVER_bitvector[128] u128;
};

// Objects with static storage duration, initialized during translation.
static double s_nan = __builtin_nan("");
static double s_nans = __builtin_nans("");
static double s_nan_5 = __builtin_nan("0x5");
static double s_nans_5 = __builtin_nans("0x5");
static double s_nan_0 = __builtin_nan("0");
static float s_nanf = __builtin_nanf("");
static float s_nansf = __builtin_nansf("");
static long double s_nanl = __builtin_nanl("");
// operations on these NaNs, and conversions
static double s_nan_plus_one = __builtin_nan("") + 1.0;
static double s_nans_plus_one = __builtin_nans("") + 1.0;
static double s_nans_5_plus_one = __builtin_nans("0x5") + 1.0;
static double s_NAN = __builtin_nanf("");
static double s_minus_NAN_plus_one = -__builtin_nanf("") + 1.0;
static float s_narrowed = __builtin_nan("0x5");

int main(void)
{
  union double_bits d;
  union float_bits f;
  union long_double_bits l;

  d.d = s_nan;
  __CPROVER_assert(d.u == 0x7ff7ffffffffffffULL, "nan is 7ff7ffffffffffff");
  __CPROVER_assert(d.u == 0x7ff4000000000000ULL, "nan is 7ff4000000000000");
  d.d = s_nans;
  __CPROVER_assert(d.u == 0x7fffffffffffffffULL, "nans is 7fffffffffffffff");
  __CPROVER_assert(d.u == 0x7ff8000000000000ULL, "nans is 7ff8000000000000");
  d.d = s_nan_5;
  __CPROVER_assert(
    d.u == 0x7ff0000000000005ULL, "nan of 0x5 is 7ff0000000000005");
  d.d = s_nans_5;
  __CPROVER_assert(
    d.u == 0x7ff8000000000005ULL, "nans of 0x5 is 7ff8000000000005");
  d.d = s_nan_0;
  __CPROVER_assert(
    d.u == 0x7ff4000000000000ULL, "nan of 0 is 7ff4000000000000");
  f.f = s_nanf;
  __CPROVER_assert(f.u == 0x7fbfffffU, "nanf is 7fbfffff");
  __CPROVER_assert(f.u == 0x7fa00000U, "nanf is 7fa00000");
  f.f = s_nansf;
  __CPROVER_assert(f.u == 0x7fffffffU, "nansf is 7fffffff");
  __CPROVER_assert(f.u == 0x7fc00000U, "nansf is 7fc00000");
  l.u128 = 0;
  l.l = s_nanl;
  __CPROVER_assert(
    sizeof(long double) == 8 && l.u64 == 0x7ff7ffffffffffffULL,
    "64-bit nanl is 7ff7ffffffffffff");
  __CPROVER_assert(
    sizeof(long double) == 16 &&
      l.u128 ==
        (((unsigned __CPROVER_bitvector[128])0x7fff7fffffffffffULL << 64) |
         0xffffffffffffffffULL),
    "128-bit nanl is 7fff7fffffffffffffffffffffffffff");
  __CPROVER_assert(
    sizeof(long double) == 16 &&
      l.u128 ==
        ((unsigned __CPROVER_bitvector[128])0x7fff400000000000ULL << 64),
    "128-bit nanl is 7fff4000000000000000000000000000");

  d.d = s_nan_plus_one;
  __CPROVER_assert(d.u == 0x7ff7ffffffffffffULL, "nan + 1 is 7ff7ffffffffffff");
  __CPROVER_assert(d.u == 0x7ffc000000000000ULL, "nan + 1 is 7ffc000000000000");
  d.d = s_nans_plus_one;
  __CPROVER_assert(
    d.u == 0x7ff7ffffffffffffULL, "nans + 1 is 7ff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0x7ff8000000000000ULL, "nans + 1 is 7ff8000000000000");
  d.d = s_nans_5_plus_one;
  __CPROVER_assert(
    d.u == 0x7ff0000000000005ULL, "nans of 0x5 + 1 is 7ff0000000000005");
  __CPROVER_assert(
    d.u == 0x7ff8000000000005ULL, "nans of 0x5 + 1 is 7ff8000000000005");
  d.d = s_NAN;
  __CPROVER_assert(
    d.u == 0x7ff7ffffffffffffULL, "NAN as double is 7ff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0x7ffc000000000000ULL, "NAN as double is 7ffc000000000000");
  d.d = s_minus_NAN_plus_one;
  __CPROVER_assert(
    d.u == 0xfff7ffffffffffffULL, "-NAN + 1 is fff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0xfffc000000000000ULL, "-NAN + 1 is fffc000000000000");
  f.f = s_narrowed;
  __CPROVER_assert(f.u == 0x7fa00000U, "narrowed nan of 0x5 is 7fa00000");
  __CPROVER_assert(f.u == 0x7fc00000U, "narrowed nan of 0x5 is 7fc00000");

  // In code that runs at execution time, the call is evaluated during
  // translation as well, but the addition is computed by the architecture.
  double x = __builtin_nans("0x5");
  d.d = x;
  __CPROVER_assert(
    d.u == 0x7ff8000000000005ULL, "nans of 0x5 at execution time");
  d.d = x + 1.0;
  __CPROVER_assert(d.u == 0x7ff4000000000005ULL, "x + 1 is 7ff4000000000005");
  __CPROVER_assert(d.u == 0x7ff7ffffffffffffULL, "x + 1 is 7ff7ffffffffffff");
  return 0;
}
