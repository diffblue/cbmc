#include <assert.h>
#include <float.h>
#include <math.h>

int __isinff(float);

int main()
{
  assert(!__isinff(FLT_MAX));
  assert(!__isinff(0.0f));
  assert(__isinff(INFINITY));
  assert(__isinff(-INFINITY));
  assert(!__isinff(NAN));
  return 0;
}
