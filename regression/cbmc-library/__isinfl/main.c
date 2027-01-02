#include <assert.h>
#include <float.h>
#include <math.h>

int __isinfl(long double);

int main()
{
  assert(!__isinfl(LDBL_MAX));
  assert(!__isinfl(0.0L));
  assert(__isinfl(INFINITY));
  assert(__isinfl(-INFINITY));
  assert(!__isinfl(NAN));
  return 0;
}
