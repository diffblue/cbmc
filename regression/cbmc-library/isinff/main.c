#include <assert.h>
#include <float.h>
#include <math.h>

int isinff(float);

int main()
{
  assert(!isinff(FLT_MAX));
  assert(!isinff(0.0f));
  assert(isinff(INFINITY));
  assert(isinff(-INFINITY));
  assert(!isinff(NAN));
  return 0;
}
