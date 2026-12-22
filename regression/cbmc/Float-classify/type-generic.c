#include <assert.h>
#include <float.h>
#include <math.h>

int main(void)
{
  // glibc's isfinite, isinf and isnan expand to GCC's type-generic
  // built-ins __builtin_isfinite, __builtin_isinf_sign and __builtin_isnan
  double d = 1.0;
  assert(isfinite(d));
  assert(!isinf(d));
  assert(!isnan(d));

  // the argument is not converted to double, where LDBL_MAX would
  // overflow to infinity
  long double ld = LDBL_MAX;
  assert(__builtin_isfinite(ld));
  assert(!__builtin_isinf(ld));
  assert(!__builtin_isnan(ld));
  assert(__builtin_isfinite(1.0f));
  assert(__builtin_isnan((long double)NAN));
  assert(__builtin_isinf((float)INFINITY));
  return 0;
}
