#include <assert.h>
#include <float.h>
#include <math.h>

int __isnanf(float);

int main()
{
  assert(!__isnanf(FLT_MAX));
  assert(!__isnanf(0.0f));
  assert(!__isnanf(INFINITY));
  assert(__isnanf(NAN));
  return 0;
}
