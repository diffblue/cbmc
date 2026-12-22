// Division overflow under all rounding modes, in both encoders (float_utilst
// for the SAT back end, float_bvt for the SMT back end, see test_smt.desc).
//
// ROUND_TO_AWAY is a round-to-nearest mode, so overflow must produce +-inf;
// the directed modes give +-inf only when they round away from zero, and the
// largest finite value otherwise. The operands are not constant, so that the
// division is not constant-folded.

#include <float.h>

// Rounding-mode encoding of src/util/ieee_float.h. Values 0-3 match the x86
// rounding-control field; 4 (ties-away) is CBMC-specific.
#define ROUND_TO_EVEN 0
#define ROUND_TO_MINUS_INF 1
#define ROUND_TO_PLUS_INF 2
#define ROUND_TO_ZERO 3
#define ROUND_TO_AWAY 4

int main()
{
  float a, b;
  __CPROVER_assume(a == FLT_MAX);
  __CPROVER_assume(b == 0.5f);

  __CPROVER_rounding_mode = ROUND_TO_EVEN;
  float r0 = a / b;
  __CPROVER_assert(__CPROVER_isinff(r0) && r0 > 0, "even: +inf");

  __CPROVER_rounding_mode = ROUND_TO_ZERO;
  float r3 = a / b;
  __CPROVER_assert(r3 == FLT_MAX, "zero: FLT_MAX");

  __CPROVER_rounding_mode = ROUND_TO_PLUS_INF;
  float r2 = a / b;
  __CPROVER_assert(__CPROVER_isinff(r2) && r2 > 0, "plus_inf: +inf");

  __CPROVER_rounding_mode = ROUND_TO_MINUS_INF;
  float r1 = a / b;
  __CPROVER_assert(r1 == FLT_MAX, "minus_inf: FLT_MAX");

  __CPROVER_rounding_mode = ROUND_TO_AWAY;
  float r4 = a / b;
  __CPROVER_assert(__CPROVER_isinff(r4) && r4 > 0, "away: +inf");

  // Negative overflow: -FLT_MAX / 0.5f
  float c;
  __CPROVER_assume(c == -FLT_MAX);

  __CPROVER_rounding_mode = ROUND_TO_EVEN;
  float rn0 = c / b;
  __CPROVER_assert(__CPROVER_isinff(rn0) && rn0 < 0, "even: -inf");

  __CPROVER_rounding_mode = ROUND_TO_MINUS_INF;
  float rn1 = c / b;
  __CPROVER_assert(__CPROVER_isinff(rn1) && rn1 < 0, "minus_inf: -inf");

  __CPROVER_rounding_mode = ROUND_TO_PLUS_INF;
  float rn2 = c / b;
  __CPROVER_assert(rn2 == -FLT_MAX, "plus_inf: -FLT_MAX");

  __CPROVER_rounding_mode = ROUND_TO_ZERO;
  float rn3 = c / b;
  __CPROVER_assert(rn3 == -FLT_MAX, "zero: -FLT_MAX");

  __CPROVER_rounding_mode = ROUND_TO_AWAY;
  float rn4 = c / b;
  __CPROVER_assert(__CPROVER_isinff(rn4) && rn4 < 0, "away: -inf");

  return 0;
}
