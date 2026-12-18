#include <assert.h>
#include <float.h>
#include <math.h>

// FreeBSD's, NetBSD's and OpenBSD's math.h implement isfinite with this
// function
int __isfinitel(long double);

int main()
{
  assert(__isfinitel(LDBL_MAX));
  assert(!__isfinitel(INFINITY));
  assert(!__isfinitel(-INFINITY));
  assert(!__isfinitel(NAN));
  return 0;
}
