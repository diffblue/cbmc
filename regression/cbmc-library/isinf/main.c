#include <assert.h>
#include <float.h>
#include <math.h>

#ifdef __GNUC__

void f00(float f)
{
  if(f > 0x1.FFFFFEp+127)
  {
    assert(isinf(f));
  }
}

#endif

int main(void)
{
#ifdef __GNUC__
  float f;

  f00(f);
#endif

  assert(isinf(INFINITY));
  assert(isinf(-HUGE_VAL));
  assert(!isinf(DBL_MAX));
  assert(!isinf(NAN));
  float nf;
  assert(!!isinf(nf) == (fpclassify(nf) == FP_INFINITE));
  double d;
  assert(!!isinf(d) == (fpclassify(d) == FP_INFINITE));
  long double ld;
  assert(!!isinf(ld) == (fpclassify(ld) == FP_INFINITE));

  return 0;
}
