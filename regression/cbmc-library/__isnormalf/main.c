#include <assert.h>
#include <float.h>
#include <math.h>

int __isnormalf(float);

int main()
{
  assert(__isnormalf(FLT_MIN));
  assert(__isnormalf(-FLT_MAX));
  assert(!__isnormalf(FLT_MIN / 2));
  assert(!__isnormalf(-0.0f));
  assert(!__isnormalf(INFINITY));
  assert(!__isnormalf(NAN));
  return 0;
}
