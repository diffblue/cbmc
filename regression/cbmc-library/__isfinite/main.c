#include <assert.h>
#include <float.h>
#include <math.h>

// FreeBSD's and OpenBSD's math.h implement isfinite with this function
int __isfinite(double);

int main()
{
  assert(__isfinite(DBL_MAX));
  assert(!__isfinite(INFINITY));
  assert(!__isfinite(-INFINITY));
  assert(!__isfinite(NAN));
  return 0;
}
