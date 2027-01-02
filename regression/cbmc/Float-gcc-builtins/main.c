#include <assert.h>
#include <float.h>
#include <math.h>

int main(void)
{
  // finite, infinite, NaN and signed-zero inputs
  assert(__builtin_isfinite(1.0f));
  assert(__builtin_isfinite(LDBL_MAX));
  assert(__builtin_isfinite(-0.0));
  assert(!__builtin_isfinite(-INFINITY));
  assert(!__builtin_isfinite(NAN));

  assert(__builtin_finite(DBL_MAX));
  assert(__builtin_finite(-0.0));
  assert(!__builtin_finite(INFINITY));
  assert(!__builtin_finite(NAN));
  assert(__builtin_finitef(FLT_MAX));
  assert(!__builtin_finitef(-INFINITY));
  assert(!__builtin_finitef(NAN));
  assert(__builtin_finitel(LDBL_MAX));
  assert(!__builtin_finitel(INFINITY));
  assert(!__builtin_finitel(NAN));

  assert(__builtin_isinf(DBL_MAX + DBL_MAX));
  assert(__builtin_isinf(-(DBL_MAX + DBL_MAX)));
  assert(!__builtin_isinf(0.0));
  assert(!__builtin_isinff(FLT_MAX));
  assert(__builtin_isinff(-INFINITY));
  assert(!__builtin_isinff(NAN));
  assert(!__builtin_isinfl(LDBL_MAX));
  assert(__builtin_isinfl(INFINITY));
  assert(!__builtin_isinfl(-0.0L));

  assert(__builtin_isinf_sign(DBL_MAX + DBL_MAX) == 1);
  assert(__builtin_isinf_sign(-(DBL_MAX + DBL_MAX)) == -1);
  assert(__builtin_isinf_sign(0.0) == 0);
  assert(__builtin_isinf_sign(NAN) == 0);

  assert(__builtin_isnan(0 * (DBL_MAX + DBL_MAX)));
  assert(!__builtin_isnan(-0.0));
  assert(!__builtin_isnanf(INFINITY));
  assert(__builtin_isnanf(NAN));
  assert(!__builtin_isnanl(LDBL_MAX));
  assert(!__builtin_isnanl(-0.0L));
  assert(__builtin_isnanl(NAN));

  assert(__builtin_isnormal(DBL_MIN));
  assert(!__builtin_isnormal(DBL_MIN / 2));
  assert(!__builtin_isnormal(-0.0f));
  assert(!__builtin_isnormal(INFINITY));
  assert(!__builtin_isnormal(NAN));

  assert(__builtin_fpclassify(0, 1, 2, 3, 4, DBL_MAX + DBL_MAX) == 1);
  assert(__builtin_fpclassify(0, 1, 2, 3, 4, 0 * (DBL_MAX + DBL_MAX)) == 0);
  assert(__builtin_fpclassify(0, 1, 2, 3, 4, 1.0) == 2);
  assert(__builtin_fpclassify(0, 1, 2, 3, 4, DBL_MIN) == 2);
  assert(__builtin_fpclassify(0, 1, 2, 3, 4, DBL_MIN / 2) == 3);
  assert(__builtin_fpclassify(0, 1, 2, 3, 4, -0.0) == 4);

  assert(__builtin_fabs(-2.0) == 2.0);
  assert(__builtin_fabs(-INFINITY) == INFINITY);
  assert(__builtin_isnan(__builtin_fabs(NAN)));
  assert(!__builtin_signbit(__builtin_fabs(-0.0)));
  assert(__builtin_fabsf(-2.0f) == 2.0f);
  assert(!__builtin_signbit(__builtin_fabsf(-0.0f)));
  assert(__builtin_fabsl(-LDBL_MAX) == LDBL_MAX);
  assert(!__builtin_signbit(__builtin_fabsl(-0.0L)));

  // and any value
  float f;
  assert(!!__builtin_isnanf(f) == (f != f));
  assert(!__builtin_signbit(__builtin_fabsf(f)));
  long double ld;
  assert(!!__builtin_finitel(ld) == (__builtin_fabsl(ld) <= LDBL_MAX));

  return 0;
}
