// __builtin_nan, __builtin_nanf, __builtin_nanl and __builtin_nans of a
// string literal, which GCC and Clang evaluate during translation, with the
// payload that they parse from the string. glibc's NAN is
// (__builtin_nanf ("")). This file is preprocessed (.i) so that the --os
// option of each test selects the compiler flavour on any host.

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

// binary128, as long double is on RISC-V (and in CBMC on x86-64)
union long_double_bits
{
  long double l;
  unsigned long long u[2];
};

// Objects with static storage duration, initialized during translation.
static double s_nan = __builtin_nan("");
static double s_hex = __builtin_nan("0x123");
static double s_dec = __builtin_nan("123");
static double s_oct = __builtin_nan("0123");
// the fraction field keeps the least significant bits of the payload
static double s_wide = __builtin_nan("0x10000000000001");
static float s_nanf = __builtin_nanf("0x123");
static long double s_nanl = __builtin_nanl("0x123");
static double s_nans = __builtin_nans("0x123");
// The signalling NaN clears the quiet bit, and sets the next one if no bit
// is left.
static double s_nans_quiet_bit = __builtin_nans("0x8000000000000");
static float s_nansf = __builtin_nansf("");
// -NAN, and -NAN + 1.0, in which the NaN operand propagates with its sign
static float s_minus_NAN = -__builtin_nanf("");
static double s_minus_NAN_plus_one = -__builtin_nanf("") + 1.0;
// the NaN operand propagates with its payload as well
static double s_hex_plus_one = __builtin_nan("0x123") + 1.0;

int main(void)
{
  union double_bits d;
  union float_bits f;
  union long_double_bits l;

  d.d = s_nan;
  __CPROVER_assert(d.u == 0x7ff8000000000000ULL, "static nan of empty string");
  d.d = s_hex;
  __CPROVER_assert(d.u == 0x7ff8000000000123ULL, "static nan of 0x123");
  d.d = s_dec;
  __CPROVER_assert(d.u == 0x7ff800000000007bULL, "static nan of 123");
  d.d = s_oct;
  __CPROVER_assert(d.u == 0x7ff8000000000053ULL, "static nan of 0123");
  d.d = s_wide;
  __CPROVER_assert(d.u == 0x7ff8000000000001ULL, "static nan of 53 bits");
  f.f = s_nanf;
  __CPROVER_assert(f.u == 0x7fc00123U, "static nanf of 0x123");
  l.l = s_nanl;
  __CPROVER_assert(
    l.u[1] == 0x7fff800000000000ULL && l.u[0] == 0x123ULL,
    "static nanl of 0x123");
  d.d = s_nans;
  __CPROVER_assert(d.u == 0x7ff0000000000123ULL, "static nans of 0x123");
  d.d = s_nans_quiet_bit;
  __CPROVER_assert(d.u == 0x7ff4000000000000ULL, "static nans of quiet bit");
  f.f = s_nansf;
  __CPROVER_assert(f.u == 0x7fa00000U, "static nansf of empty string");
  f.f = s_minus_NAN;
  __CPROVER_assert(f.u == 0xffc00000U, "static -NAN");
  __CPROVER_assert(
    __CPROVER_isnand(s_minus_NAN_plus_one) &&
      __CPROVER_signd(s_minus_NAN_plus_one),
    "static -NAN + 1.0 is negative");
  d.d = s_hex_plus_one;
  __CPROVER_assert(
    d.u == 0x7ff8000000000123ULL,
    "static nan of 0x123 + 1.0 keeps the payload");

  // In code that runs at execution time, the compilers evaluate these calls
  // during translation as well if they parse the string; otherwise they
  // call nan, which in glibc returns the NaN without payload for these
  // strings. CBMC's library model parses the string as GCC does during
  // translation, which gives -1 the payload 1 (see
  // builtin-nan-clang-glibc-nan.desc).
  d.d = __builtin_nan("0x5");
  __CPROVER_assert(d.u == 0x7ff8000000000005ULL, "nan of 0x5");
  // GCC skips white space and a sign; Clang does not parse these
  d.d = __builtin_nan("-1");
  __CPROVER_assert(d.u == 0x7ff8000000000001ULL, "nan of -1 has payload 1");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("-1")), "nan of -1 is constant");
  // Clang parses binary numbers; GCC does not
  d.d = __builtin_nan("0b101");
  __CPROVER_assert(d.u == 0x7ff8000000000005ULL, "nan of 0b101 has payload 5");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("0b101")), "nan of 0b101 is constant");
  d.d = __builtin_nan("abc");
  __CPROVER_assert(d.u == 0x7ff8000000000000ULL, "nan of abc has no payload");

  // An argument that is not a string literal: the call happens at execution
  // time, and CBMC's library model evaluates it. (With -O2, GCC and Clang
  // propagate the string to the call, and __builtin_constant_p is 1.)
  const char *tag = "0x123";
  d.d = __builtin_nan(tag);
  __CPROVER_assert(
    __CPROVER_isnand(d.d) && !__CPROVER_signd(d.d), "nan of tag is positive");
  __CPROVER_assert(
    __builtin_constant_p(__builtin_nan("")), "nan of empty string is constant");
  __CPROVER_assert(
    !__builtin_constant_p(__builtin_nan(tag)), "nan of tag is not constant");
  return 0;
}
