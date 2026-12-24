// The bits of NaN results of evaluations during translation on HPPA, SH-4
// and legacy MIPS, where a NaN whose most significant fraction bit is set
// is signalling. GCC uses this encoding when it evaluates constant
// expressions for these targets (mips_single_format and the like in
// gcc/real.cc), whereas Clang (LLVM's APFloat) uses the encoding of IEEE
// 754-2008 also for MIPS. The assertions name the bits that they check.
// This file is preprocessed (.i) so that the --os option of each test
// selects the compiler flavour on any host.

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

// Objects with static storage duration, initialized during translation.
// 1e308 * 10.0 is an infinity.
static double s_div_zero = 0.0 / 0.0;
static double s_div_neg_zero = 0.0 / -0.0;
static double s_inf_minus_inf = (1e308 * 10.0) - (1e308 * 10.0);
static float s_div_zero_f = 0.0f / 0.0f;
// conversions of the NaN of an invalid operation
static double s_widened = (double)(0.0f / 0.0f);
static float s_narrowed = (float)(0.0 / 0.0);
// a NaN operand, which propagates
static double s_one_plus_nan = 1.0 + -(0.0 / 0.0);

int main(void)
{
  union double_bits d;
  union float_bits f;

  d.d = s_div_zero;
  __CPROVER_assert(
    d.u == 0x7ff7ffffffffffffULL, "static 0/0 is 7ff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0x7ff8000000000000ULL, "static 0/0 is 7ff8000000000000");
  d.d = s_div_neg_zero;
  __CPROVER_assert(
    d.u == 0xfff7ffffffffffffULL, "static 0/-0 is fff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0xfff8000000000000ULL, "static 0/-0 is fff8000000000000");
  __CPROVER_assert(
    d.u == 0x7ff8000000000000ULL, "static 0/-0 is 7ff8000000000000");
  d.d = s_inf_minus_inf;
  __CPROVER_assert(
    d.u == 0x7ff7ffffffffffffULL, "static inf-inf is 7ff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0x7ff8000000000000ULL, "static inf-inf is 7ff8000000000000");
  f.f = s_div_zero_f;
  __CPROVER_assert(f.u == 0x7fbfffffU, "static float 0/0 is 7fbfffff");
  __CPROVER_assert(f.u == 0x7fc00000U, "static float 0/0 is 7fc00000");
  d.d = s_widened;
  __CPROVER_assert(
    d.u == 0x7ff7ffffffffffffULL, "static widened 0/0 is 7ff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0x7ff8000000000000ULL, "static widened 0/0 is 7ff8000000000000");
  f.f = s_narrowed;
  __CPROVER_assert(f.u == 0x7fbfffffU, "static narrowed 0/0 is 7fbfffff");
  __CPROVER_assert(f.u == 0x7fc00000U, "static narrowed 0/0 is 7fc00000");
  d.d = s_one_plus_nan;
  __CPROVER_assert(
    d.u == 0xfff7ffffffffffffULL, "static 1+NaN is fff7ffffffffffff");
  __CPROVER_assert(
    d.u == 0xfff8000000000000ULL, "static 1+NaN is fff8000000000000");

  // the same operation at execution time, which the architecture computes
  double zero;
  __CPROVER_assume(zero == 0.0 && !__CPROVER_signd(zero));
  d.d = zero / zero;
  __CPROVER_assert(d.u == 0x7ff7ffffffffffffULL, "0/0 is 7ff7ffffffffffff");
  __CPROVER_assert(d.u == 0x7ff4000000000000ULL, "0/0 is 7ff4000000000000");
  __CPROVER_assert(d.u == 0x7fffffffffffffffULL, "0/0 is 7fffffffffffffff");
  return 0;
}
