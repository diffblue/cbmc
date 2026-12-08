#include <assert.h>
#include <float.h>
#include <math.h>

int main()
{
  assert(!__builtin_isinfl(LDBL_MAX));
  assert(__builtin_isinfl((long double)INFINITY));
  return 0;
}
