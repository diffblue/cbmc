#include <assert.h>
#include <float.h>
#include <math.h>

int __isnormal(double);

int main()
{
  assert(__isnormal(DBL_MIN));
  assert(__isnormal(-DBL_MAX));
  assert(!__isnormal(DBL_MIN / 2));
  assert(!__isnormal(-0.0));
  assert(!__isnormal(INFINITY));
  assert(!__isnormal(NAN));
  return 0;
}
