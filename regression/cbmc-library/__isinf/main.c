#include <assert.h>
#include <float.h>
#include <math.h>

int __isinf(double);

int main()
{
  assert(!__isinf(DBL_MAX));
  assert(!__isinf(0.0));
  assert(__isinf(INFINITY));
  assert(__isinf(-INFINITY));
  assert(!__isinf(NAN));
  return 0;
}
