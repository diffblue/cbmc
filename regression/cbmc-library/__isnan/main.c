#include <assert.h>
#include <float.h>
#include <math.h>

int __isnan(double);

int main()
{
  assert(!__isnan(DBL_MAX));
  assert(!__isnan(0.0));
  assert(!__isnan(INFINITY));
  assert(__isnan(NAN));
  return 0;
}
