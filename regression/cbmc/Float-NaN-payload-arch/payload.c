#include <math.h>

// The bit patterns of NaN results, which depend on the architecture: whether
// it propagates a NaN operand (quieted, with its payload) or returns the
// default NaN, which NaN operand it propagates, how it quiets a signalling
// NaN, and its default NaN. The .desc files select the architecture with
// --arch and -DARCH_..., which selects the expected results in E(...) (in the
// order x86_64, arm64, riscv64, sparc64, mips, hppa). Compiled with -DNATIVE
// and -DARCH_..., this program prints the results of the machine it runs on
// and whether they are the expected ones.

#if defined(ARCH_X86_64)
#  define E(x86_64, arm64, riscv64, sparc64, mips, hppa) (x86_64)
#elif defined(ARCH_ARM64)
#  define E(x86_64, arm64, riscv64, sparc64, mips, hppa) (arm64)
#elif defined(ARCH_RISCV64)
#  define E(x86_64, arm64, riscv64, sparc64, mips, hppa) (riscv64)
#elif defined(ARCH_SPARC64)
#  define E(x86_64, arm64, riscv64, sparc64, mips, hppa) (sparc64)
#elif defined(ARCH_MIPS)
#  define E(x86_64, arm64, riscv64, sparc64, mips, hppa) (mips)
#elif defined(ARCH_HPPA)
#  define E(x86_64, arm64, riscv64, sparc64, mips, hppa) (hppa)
#else
#  error "no architecture selected"
#endif

// With --nan-with-nondet-sign, only the bits other than the sign are
// deterministic.
#ifdef NONDET_SIGN
#  define MASK32 0x7FFFFFFFu
#  define MASK64 0x7FFFFFFFFFFFFFFFull
#else
#  define MASK32 0xFFFFFFFFu
#  define MASK64 0xFFFFFFFFFFFFFFFFull
#endif

#ifdef NATIVE
#  include <stdio.h>
#  define CHECK32(name, r, expected)                                           \
    do                                                                         \
    {                                                                          \
      union                                                                    \
      {                                                                        \
        float f;                                                               \
        unsigned int i;                                                        \
      } r_;                                                                    \
      r_.f = (r);                                                              \
      printf(                                                                  \
        "%s %08x %s\n",                                                        \
        name,                                                                  \
        r_.i,                                                                  \
        r_.i == (expected) ? "as expected" : "UNEXPECTED");                    \
    } while(0)
#  define CHECK64(name, r, expected)                                           \
    do                                                                         \
    {                                                                          \
      union                                                                    \
      {                                                                        \
        double d;                                                              \
        unsigned long long i;                                                  \
      } r_;                                                                    \
      r_.d = (r);                                                              \
      printf(                                                                  \
        "%s %016llx %s\n",                                                     \
        name,                                                                  \
        r_.i,                                                                  \
        r_.i == (expected) ? "as expected" : "UNEXPECTED");                    \
    } while(0)
#  define OPERAND volatile
#else
#  define CHECK32(name, r, expected)                                           \
    do                                                                         \
    {                                                                          \
      union                                                                    \
      {                                                                        \
        float f;                                                               \
        unsigned int i;                                                        \
      } r_;                                                                    \
      r_.f = (r);                                                              \
      __CPROVER_assert((r_.i & MASK32) == ((expected) & MASK32), name);        \
    } while(0)
#  define CHECK64(name, r, expected)                                           \
    do                                                                         \
    {                                                                          \
      union                                                                    \
      {                                                                        \
        double d;                                                              \
        unsigned long long i;                                                  \
      } r_;                                                                    \
      r_.d = (r);                                                              \
      __CPROVER_assert((r_.i & MASK64) == ((expected) & MASK64), name);        \
    } while(0)
#  define OPERAND
#endif

#ifdef NONDET
// The operands are nondeterministic, so that the solver encodings rather
// than constant folding compute the results.
unsigned int nondet_unsigned_int(void);
unsigned long long nondet_unsigned_long_long(void);
#  define OPERAND32(name, bits)                                                \
    union                                                                      \
    {                                                                          \
      unsigned int i;                                                          \
      float f;                                                                 \
    } name;                                                                    \
    name.i = nondet_unsigned_int();                                            \
    __CPROVER_assume(name.i == (bits))
#  define OPERAND64(name, bits)                                                \
    union                                                                      \
    {                                                                          \
      unsigned long long i;                                                    \
      double d;                                                                \
    } name;                                                                    \
    name.i = nondet_unsigned_long_long();                                      \
    __CPROVER_assume(name.i == (bits))
#else
#  define OPERAND32(name, bits)                                                \
    union                                                                      \
    {                                                                          \
      unsigned int i;                                                          \
      float f;                                                                 \
    } name = {(bits)}
#  define OPERAND64(name, bits)                                                \
    union                                                                      \
    {                                                                          \
      unsigned long long i;                                                    \
      double d;                                                                \
    } name = {(bits)}
#endif

int main(void)
{
  // With the IEEE 754-2008 encoding, qn and qp are quiet and sp is
  // signalling; on HPPA and legacy MIPS, whose quiet NaNs have the most
  // significant fraction bit clear, qn and qp are signalling and sp is quiet.
  OPERAND32(uqn, 0xFFC00001u);
  OPERAND32(uqp, 0x7FC00002u);
  OPERAND32(usp, 0x7F800003u);
  // a NaN with only the least significant fraction bit set, one with all
  // fraction bits set, and one with the most and the least significant
  // fraction bits set
  OPERAND64(udlow, 0x7FF0000000000001ull);
  OPERAND64(udhigh, 0xFFFFFFFFE0000000ull);
  OPERAND64(udq, 0x7FF8000000000001ull);
  OPERAND float qn = uqn.f, qp = uqp.f, sp = usp.f;
  OPERAND double dlow = udlow.d, dhigh = udhigh.d, dq = udq.d;
  OPERAND float one = 1.0f, zero = 0.0f, inf = INFINITY;
  OPERAND double done = 1.0, dzero = 0.0;

  // one NaN operand
  CHECK32(
    "qn_plus_1",
    qn + one,
    E(0xFFC00001u,
      0xFFC00001u,
      0x7FC00000u,
      0xFFC00001u,
      0x7FBFFFFFu,
      0xFFA00001u));
  CHECK32(
    "sp_plus_1",
    sp + one,
    E(0x7FC00003u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0x7F800003u));
  CHECK32(
    "1_minus_sp",
    one - sp,
    E(0x7FC00003u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0x7F800003u));
  // the simplifier rewrites a division by one of a nondeterministic operand
  CHECK32(
    "sp_div_1",
    sp / one,
    E(0x7FC00003u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0x7F800003u));
  CHECK32(
    "qn_div_1",
    qn / 1.0f,
    E(0xFFC00001u,
      0xFFC00001u,
      0x7FC00000u,
      0xFFC00001u,
      0x7FBFFFFFu,
      0xFFA00001u));
  CHECK32(
    "rint_sp",
    rintf(sp),
    E(0x7FC00003u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0x7F800003u));
#ifndef NO_FMOD
  // The SMT2 back end does not support fmod (floatbv_mod) without the
  // floating-point theory.
  CHECK32(
    "fmod_sp_1",
    fmodf(sp, one),
    E(0x7FC00003u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0x7F800003u));
#endif
  CHECK32(
    "sqrt_sp",
    sqrtf(sp),
    E(0x7FC00003u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0x7F800003u));
  CHECK64(
    "dlow_plus_1",
    dlow + done,
    E(0x7FF8000000000001ull,
      0x7FF8000000000001ull,
      0x7FF8000000000000ull,
      0x7FF8000000000001ull,
      0x7FF7FFFFFFFFFFFFull,
      0x7FF0000000000001ull));

  // two NaN operands
  CHECK32(
    "qn_times_sp",
    qn * sp,
    E(0xFFC00001u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0xFFA00001u));
  CHECK32(
    "sp_div_qn",
    sp / qn,
    E(0x7FC00003u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0xFFA00001u));
  CHECK32(
    "qp_plus_qn",
    qp + qn,
    E(0x7FC00002u,
      0x7FC00002u,
      0x7FC00000u,
      0xFFC00001u,
      0x7FBFFFFFu,
      0x7FA00002u));
  CHECK32(
    "fma_qn_1_sp",
    fmaf(qn, one, sp),
    E(0xFFC00001u,
      0x7FC00003u,
      0x7FC00000u,
      0x7FC00003u,
      0x7FBFFFFFu,
      0xFFA00001u));
  CHECK32(
    "fma_0_inf_qn",
    fmaf(zero, inf, qn),
    E(0xFFC00001u,
      0x7FC00000u,
      0x7FC00000u,
      0xFFC00001u,
      0x7FBFFFFFu,
      0xFFA00001u));

  // no NaN operand: the default NaN
  CHECK32(
    "0_div_0",
    zero / zero,
    E(0xFFC00000u,
      0x7FC00000u,
      0x7FC00000u,
      0x7FFFFFFFu,
      0x7FBFFFFFu,
      0x7FA00000u));
  CHECK32(
    "inf_minus_inf",
    inf - inf,
    E(0xFFC00000u,
      0x7FC00000u,
      0x7FC00000u,
      0x7FFFFFFFu,
      0x7FBFFFFFu,
      0x7FA00000u));
  CHECK64(
    "d_0_div_0",
    dzero / dzero,
    E(0xFFF8000000000000ull,
      0x7FF8000000000000ull,
      0x7FF8000000000000ull,
      0x7FFFFFFFFFFFFFFFull,
      0x7FF7FFFFFFFFFFFFull,
      0x7FF4000000000000ull));

  // conversions keep the most significant bits of the payload
  CHECK64(
    "double_qn",
    (double)qn,
    E(0xFFF8000020000000ull,
      0xFFF8000020000000ull,
      0x7FF8000000000000ull,
      0xFFF8000020000000ull,
      0x7FF7FFFFFFFFFFFFull,
      0xFFF4000020000000ull));
  CHECK64(
    "double_sp",
    (double)sp,
    E(0x7FF8000060000000ull,
      0x7FF8000060000000ull,
      0x7FF8000000000000ull,
      0x7FF8000060000000ull,
      0x7FF7FFFFFFFFFFFFull,
      0x7FF0000060000000ull));
  CHECK32(
    "float_dq",
    (float)dq,
    E(0x7FC00000u,
      0x7FC00000u,
      0x7FC00000u,
      0x7FC00000u,
      0x7FBFFFFFu,
      0x7FA00000u));
  CHECK32(
    "float_dlow",
    (float)dlow,
    E(0x7FC00000u,
      0x7FC00000u,
      0x7FC00000u,
      0x7FC00000u,
      0x7FBFFFFFu,
      0x7FA00000u));
  CHECK32(
    "float_dhigh",
    (float)dhigh,
    E(0xFFFFFFFFu,
      0xFFFFFFFFu,
      0x7FC00000u,
      0xFFFFFFFFu,
      0x7FBFFFFFu,
      0xFFBFFFFFu));

  // the bit operations keep the payload and do not quiet
  CHECK32(
    "minus_sp",
    -sp,
    E(0xFF800003u,
      0xFF800003u,
      0xFF800003u,
      0xFF800003u,
      0xFF800003u,
      0xFF800003u));
  CHECK32(
    "fabs_qn",
    fabsf(qn),
    E(0x7FC00001u,
      0x7FC00001u,
      0x7FC00001u,
      0x7FC00001u,
      0x7FC00001u,
      0x7FC00001u));

#ifndef NATIVE
  __CPROVER_assert(0, "the end is reachable");
#endif
  return 0;
}
