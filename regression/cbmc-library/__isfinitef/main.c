#include <assert.h>
#include <float.h>
#include <math.h>

// FreeBSD's, NetBSD's and OpenBSD's math.h implement isfinite with this
// function
int __isfinitef(float);

int main()
{
  assert(__isfinitef(FLT_MAX));
  assert(!__isfinitef(INFINITY));
  assert(!__isfinitef(-INFINITY));
  assert(!__isfinitef(NAN));
  return 0;
}
