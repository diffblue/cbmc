#include <assert.h>
#include <math.h>

int __issignaling(double);

int main()
{
  double d1, d2;
  __CPROVER_assume(!isnan(d1) || !isnan(d2));
  double r = fmin(d1, d2);
  // glibc ignores a quiet NaN argument, and returns a NaN for a signalling
  // one (see nan.c in ../fmax for the NaN results)
  assert(!isnan(d1) || __issignaling(d1) || r == d2);
  assert(!isnan(d2) || __issignaling(d2) || r == d1);
  assert(!(__issignaling(d1) || __issignaling(d2)) || isnan(r));
  assert(isnan(d1) || isnan(d2) || (d1 < d2 ? r == d1 : r == d2));
  return 0;
}
