#include <assert.h>
#include <float.h>
#include <math.h>

int isinfl(long double);

int main()
{
  assert(!isinfl(LDBL_MAX));
  assert(!isinfl(0.0L));
  assert(isinfl(INFINITY));
  assert(isinfl(-INFINITY));
  assert(!isinfl(NAN));
  return 0;
}
