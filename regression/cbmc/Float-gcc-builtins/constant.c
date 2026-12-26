#include <float.h>
#include <math.h>

// GCC evaluates these built-ins in constant expressions.
_Static_assert(__builtin_isfinite(1.0), "");
_Static_assert(__builtin_isfinite(-0.0f), "");
_Static_assert(__builtin_isfinite(LDBL_MAX), "");
_Static_assert(!__builtin_isfinite(INFINITY), "");
_Static_assert(!__builtin_isfinite(-HUGE_VALL), "");

_Static_assert(__builtin_finite(DBL_MAX), "");
_Static_assert(!__builtin_finite(INFINITY), "");
_Static_assert(__builtin_finitef(FLT_MAX), "");
_Static_assert(!__builtin_finitef(-INFINITY), "");
_Static_assert(__builtin_finitel(LDBL_MAX), "");
_Static_assert(!__builtin_finitel(HUGE_VALL), "");

_Static_assert(__builtin_isinff(INFINITY), "");
_Static_assert(!__builtin_isinff(FLT_MAX), "");
_Static_assert(__builtin_isinfl(-HUGE_VALL), "");
_Static_assert(!__builtin_isinfl(LDBL_MAX), "");
_Static_assert(!__builtin_isnanf(INFINITY), "");
_Static_assert(!__builtin_isnanl(LDBL_MAX), "");

_Static_assert(!__builtin_isinf(0.0), "");
_Static_assert(__builtin_isinf_sign(-INFINITY) == -1, "");
_Static_assert(__builtin_isnormal(DBL_MIN), "");
_Static_assert(__builtin_fpclassify(0, 1, 2, 3, 4, -0.0) == 4, "");

_Static_assert(__builtin_fabs(-2.0) == 2.0, "");
_Static_assert(__builtin_fabsf(-2.0f) == 2.0f, "");
_Static_assert(__builtin_fabsl(-LDBL_MAX) == LDBL_MAX, "");

int main(void)
{
  return 0;
}
