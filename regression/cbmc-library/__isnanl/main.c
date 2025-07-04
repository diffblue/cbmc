#include <assert.h>
#include <float.h>
#include <math.h>

int __isnanl(long double);

int main()
{
  assert(!__isnanl(LDBL_MAX));
  assert(!__isnanl(0.0L));
  assert(!__isnanl(INFINITY));
  assert(__isnanl(NAN));
  return 0;
}
