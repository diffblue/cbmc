#include <math.h>

// The sign of NaN results of operations with several NaN operands, which
// depends on the architecture's rule for which NaN operand is propagated
// (preferring signalling NaNs or not, and in which operand order), and on
// its rule for fma(0, inf, NaN). The .desc files state which properties
// hold. Compiled with -DNATIVE, this program prints the results of the
// machine it runs on instead.

#ifdef NATIVE
#  include <stdio.h>
#  include <string.h>
#  define CHECK(name, r)                                                       \
    do                                                                         \
    {                                                                          \
      float r_ = (r);                                                          \
      unsigned int b_;                                                         \
      memcpy(&b_, &r_, sizeof(b_));                                            \
      printf(                                                                  \
        "%s %s %08x\n",                                                        \
        name,                                                                  \
        isnan(r_) ? (signbit(r_) ? "negative" : "positive") : "number",        \
        b_);                                                                   \
    } while(0)
#  define OPERAND volatile
#else
#  define CHECK(name, r)                                                       \
    do                                                                         \
    {                                                                          \
      float r_ = (r);                                                          \
      __CPROVER_assert(__CPROVER_isnanf(r_), name " is a NaN");                \
      __CPROVER_assert(__CPROVER_signf(r_), name " is negative");              \
      __CPROVER_assert(!__CPROVER_signf(r_), name " is positive");             \
    } while(0)
#  define OPERAND
#endif

#ifdef NONDET
// The operands are nondeterministic, so that the solver encodings rather
// than constant folding compute the results.
unsigned int nondet_unsigned_int(void);
#  define NAN_OPERAND(name, mask_value, low_bits_nonzero)                      \
    union                                                                      \
    {                                                                          \
      unsigned int i;                                                          \
      float f;                                                                 \
    } name = {nondet_unsigned_int()};                                          \
    __CPROVER_assume((name.i & 0xFFC00000u) == (mask_value));                  \
    __CPROVER_assume(!(low_bits_nonzero) || (name.i & 0x003FFFFFu) != 0)
#else
#  define NAN_OPERAND(name, value, unused)                                     \
    union                                                                      \
    {                                                                          \
      unsigned int i;                                                          \
      float f;                                                                 \
    } name = {(value) | 1u}
#endif

int main(void)
{
  // negative and positive quiet NaNs, and negative and positive signalling
  // NaNs (the most significant fraction bit is clear)
  NAN_OPERAND(uqn, 0xFFC00000u, 0);
  NAN_OPERAND(uqp, 0x7FC00000u, 0);
  NAN_OPERAND(usn, 0xFF800000u, 1);
  NAN_OPERAND(usp, 0x7F800000u, 1);
  OPERAND float qn = uqn.f, qp = uqp.f, sn = usn.f, sp = usp.f;
  OPERAND float one = 1.0f, zero = 0.0f, inf = INFINITY;

  // two NaN operands
  CHECK("qn_plus_qp", qn + qp);
  CHECK("qp_plus_qn", qp + qn);
  CHECK("qn_plus_sp", qn + sp);
  CHECK("sp_plus_qn", sp + qn);
  CHECK("sn_minus_qp", sn - qp);
  CHECK("qp_times_sn", qp * sn);
  CHECK("qn_div_sp", qn / sp);

  // fused multiply-add a * b + c with two NaN operands
  CHECK("fma_qn_qp_1", fmaf(qn, qp, one));
  CHECK("fma_qp_qn_1", fmaf(qp, qn, one));
  CHECK("fma_qn_1_qp", fmaf(qn, one, qp));
  CHECK("fma_1_qn_qp", fmaf(one, qn, qp));
  CHECK("fma_sn_1_qp", fmaf(sn, one, qp));
  CHECK("fma_qn_1_sp", fmaf(qn, one, sp));
  CHECK("fma_qn_sp_1", fmaf(qn, sp, one));

  // 0 * inf + NaN: the NaN addend or the default NaN
  CHECK("fma_0_inf_qn", fmaf(zero, inf, qn));
  CHECK("fma_0_inf_qp", fmaf(zero, inf, qp));
  CHECK("fma_inf_0_sn", fmaf(inf, zero, sn));

  return 0;
}
