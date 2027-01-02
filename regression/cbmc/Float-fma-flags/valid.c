// The library's fma, fmaf and fmal must raise FE_INVALID only for an
// invalid operation (IEEE 754 7.2), and none of these calls is one. The
// model of feraiseexcept fails an assertion if they raise it.

#include <assert.h>
#include <math.h>

int main(void)
{
  // a finite product and an infinite addend
  assert(fma(2.0, 3.0, -INFINITY) == -INFINITY);
  assert(fmaf(2.0f, 3.0f, INFINITY) == INFINITY);
  assert(fmal(2.0L, 3.0L, -INFINITY) == -INFINITY);

  // an infinite product and an infinite addend of the same sign
  assert(fma(-INFINITY, 2.0, -INFINITY) == -INFINITY);
  assert(fmaf(INFINITY, -2.0f, -INFINITY) == -INFINITY);
  assert(fmal(INFINITY, 2.0L, INFINITY) == INFINITY);

  // A NaN factor, of either sign, makes the product NaN, so that there is
  // no inf - inf.
  double nd;
  float nf;
  long double nl;
  __CPROVER_assume(isnan(nd) && isnan(nf) && isnan(nl));
  assert(isnan(fma(nd, -INFINITY, INFINITY)));
  assert(isnan(fma(INFINITY, nd, -INFINITY)));
  assert(isnan(fmaf(INFINITY, nf, -INFINITY)));
  assert(isnan(fmaf(nf, -INFINITY, INFINITY)));
  assert(isnan(fmal(INFINITY, nl, -INFINITY)));
  assert(isnan(fmal(nl, INFINITY, -INFINITY)));
  return 0;
}
