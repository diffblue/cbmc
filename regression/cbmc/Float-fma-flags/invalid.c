// Each .desc selects, with -DFMA and -DCASE, one call of fma, fmaf or fmal
// that is an invalid operation (IEEE 754 7.2), for which the library's
// model must raise FE_INVALID. The model of feraiseexcept then fails an
// assertion.

#include <math.h>

int main(void)
{
  double inf = INFINITY;
#if CASE == 1
  FMA(inf, 1, -inf); // inf - inf
#elif CASE == 2
  FMA(inf, -2, inf); // -inf + inf
#else
  FMA(0, inf, 1); // 0 * inf
#endif
  return 0;
}
