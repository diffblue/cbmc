#include <assert.h>
#include <float.h>
#include <math.h>

// NetBSD's math.h implements isfinite with this function
int __isfinited(double);

int main()
{
  assert(__isfinited(DBL_MAX));
  assert(!__isfinited(INFINITY));
  assert(!__isfinited(-INFINITY));
  assert(!__isfinited(NAN));
  return 0;
}
