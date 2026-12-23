#include <float.h>
#include <math.h>

// GCC evaluates these built-ins in constant expressions.
_Static_assert(__builtin_isfinite(1.0), "");
_Static_assert(__builtin_isfinite(-0.0f), "");
_Static_assert(__builtin_isfinite(LDBL_MAX), "");
_Static_assert(!__builtin_isfinite(INFINITY), "");
_Static_assert(!__builtin_isfinite(-HUGE_VALL), "");

int main(void)
{
  return 0;
}
