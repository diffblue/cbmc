#include <math.h>

// The sign of NaN results of arithmetic operations and conversions, which
// depends on the architecture (or is nondeterministic with
// --nan-with-nondet-sign). Each result r is checked to be a NaN, and to be
// negative and positive, respectively: the .desc files state which of these
// properties hold.
#define CHECK_SIGN(name, is_nan, sign, r)                                      \
  do                                                                           \
  {                                                                            \
    __CPROVER_assert(is_nan(r), name " is a NaN");                             \
    __CPROVER_assert(sign(r), name " is negative");                            \
    __CPROVER_assert(!sign(r), name " is positive");                           \
  } while(0)

#define CHECK(name, r) CHECK_SIGN(name, __CPROVER_isnanf, __CPROVER_signf, r)
#define CHECK_D(name, r) CHECK_SIGN(name, __CPROVER_isnand, __CPROVER_signd, r)

#ifdef NONDET
// The operands are nondeterministic, so that the solver encodings rather
// than constant folding compute the results.
float nondet_float(void);
double nondet_double(void);
#endif

int main(void)
{
#ifdef NONDET
  float n = nondet_float();
  __CPROVER_assume(__CPROVER_isnanf(n) && __CPROVER_signf(n));
  float p = nondet_float();
  __CPROVER_assume(__CPROVER_isnanf(p) && !__CPROVER_signf(p));
  double nd = nondet_double();
  __CPROVER_assume(__CPROVER_isnand(nd) && __CPROVER_signd(nd));
  float zero = nondet_float();
  __CPROVER_assume(zero == 0.0f && !__CPROVER_signf(zero));
  float inf = nondet_float();
  __CPROVER_assume(__CPROVER_isinff(inf) && !__CPROVER_signf(inf));
  float one = nondet_float();
  __CPROVER_assume(one == 1.0f);
#else
  // 0xFFC00001, 0x7FC00002 and 0xFFF8000000000001
  union
  {
    unsigned int i;
    float f;
  } un = {0xFFC00001u}, up = {0x7FC00002u};
  union
  {
    unsigned long long i;
    double d;
  } und = {0xFFF8000000000001ull};
  float n = un.f;
  float p = up.f;
  double nd = und.d;
  float zero = 0.0f;
  float inf = 1.0f / zero;
  float one = 1.0f;
#endif

  // a NaN operand
  CHECK_D("convert_n", (double)n);
  CHECK("narrow_n", (float)nd);
  CHECK("n_plus_1", n + one);
  CHECK("1_minus_n", one - n);
  CHECK("n_times_1", n * one);
  CHECK("n_div_1", n / one);
  CHECK("fma_n", fmaf(one, one, n));
  CHECK("rint_n", rintf(n));

  // two NaN operands: the first one is taken
  CHECK("n_plus_p", n + p);
  CHECK("p_plus_n", p + n);

  // invalid operations: the default NaN
  CHECK("0_div_0", zero / zero);
  CHECK("inf_minus_inf", inf - inf);
  CHECK("0_times_inf", zero * inf);

  // bit operations set the sign
  CHECK("minus_n", -n);
  CHECK("fabs_n", fabsf(n));
  CHECK("copysign_n", copysignf(n, one));
  CHECK("copysign_p", copysignf(p, -one));

  return 0;
}
