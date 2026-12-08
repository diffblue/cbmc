#include <assert.h>
#include <float.h>
#include <math.h>

int main()
{
  assert(!__builtin_isnanl(LDBL_MAX));
  assert(__builtin_isnanl((long double)NAN));
  return 0;
}
