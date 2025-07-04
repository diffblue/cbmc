#include <assert.h>
#include <float.h>
#include <math.h>

int isnanf(float);

int main()
{
  assert(!isnanf(FLT_MAX));
  assert(!isnanf(0.0f));
  assert(!isnanf(INFINITY));
  assert(isnanf(NAN));
  return 0;
}
