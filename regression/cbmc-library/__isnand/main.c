#include <assert.h>
#include <float.h>
#include <math.h>

// NetBSD's math.h implements isnan with this function
int __isnand(double);

int main()
{
  assert(!__isnand(DBL_MAX));
  assert(!__isnand(INFINITY));
  assert(__isnand(NAN));
  return 0;
}
