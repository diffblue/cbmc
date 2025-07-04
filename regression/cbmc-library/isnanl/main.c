#include <assert.h>
#include <float.h>
#include <math.h>

int isnanl(long double);

int main()
{
  assert(!isnanl(LDBL_MAX));
  assert(!isnanl(0.0L));
  assert(!isnanl(INFINITY));
  assert(isnanl(NAN));
  return 0;
}
