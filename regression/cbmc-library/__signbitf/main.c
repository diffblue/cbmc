#include <assert.h>
#include <float.h>
#include <math.h>

int __signbitf(float);

int main()
{
  assert(__signbitf(-1.0f));
  assert(!__signbitf(1.0f));
  assert(__signbitf(-0.0f));
  assert(!__signbitf(0.0f));
  assert(__signbitf(-INFINITY));
  assert(!__signbitf(INFINITY));
  return 0;
}
