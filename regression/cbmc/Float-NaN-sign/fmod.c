#include <math.h>

float nondet_float(void);

int main(void)
{
  float n = nondet_float();
  __CPROVER_assume(__CPROVER_isnanf(n) && __CPROVER_signf(n));
  float inf = nondet_float();
  __CPROVER_assume(__CPROVER_isinff(inf) && !__CPROVER_signf(inf));

  // fmod(x, inf) is x for a finite x; for a NaN x, the result is a NaN
  // with the sign that the architecture gives it
  float r = fmodf(n, inf);
  __CPROVER_assert(__CPROVER_isnanf(r), "fmod_n_inf is a NaN");
  __CPROVER_assert(__CPROVER_signf(r), "fmod_n_inf is negative");
  __CPROVER_assert(!__CPROVER_signf(r), "fmod_n_inf is positive");

  float r2 = fmodf(n, 2.0f);
  __CPROVER_assert(__CPROVER_isnanf(r2), "fmod_n_2 is a NaN");
  __CPROVER_assert(__CPROVER_signf(r2), "fmod_n_2 is negative");
  __CPROVER_assert(!__CPROVER_signf(r2), "fmod_n_2 is positive");

  return 0;
}
