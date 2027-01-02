#include <assert.h>
#include <float.h>
#include <math.h>

int main()
{
  assert(isnormal(1.0));
  assert(isnormal(DBL_MIN));
  assert(!isnormal(DBL_MIN / 2));
  assert(!isnormal(0.0));
  assert(!isnormal(INFINITY));
  assert(!isnormal(NAN));
  float f;
  assert(!!isnormal(f) == (fpclassify(f) == FP_NORMAL));
  double d;
  assert(!!isnormal(d) == (fpclassify(d) == FP_NORMAL));
  long double ld;
  assert(!!isnormal(ld) == (fpclassify(ld) == FP_NORMAL));
  return 0;
}
