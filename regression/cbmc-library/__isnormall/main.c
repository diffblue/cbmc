#include <assert.h>
#include <float.h>
#include <math.h>

int __isnormall(long double);

int main()
{
  assert(__isnormall(LDBL_MIN));
  assert(__isnormall(-LDBL_MAX));
  assert(!__isnormall(LDBL_MIN / 2));
  assert(!__isnormall(-0.0L));
  assert(!__isnormall(INFINITY));
  assert(!__isnormall(NAN));
  return 0;
}
