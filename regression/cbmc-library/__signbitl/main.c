#include <assert.h>
#include <float.h>
#include <math.h>

int __signbitl(long double);

int main()
{
  assert(__signbitl(-1.0L));
  assert(!__signbitl(1.0L));
  assert(__signbitl(-0.0L));
  assert(!__signbitl(0.0L));
  assert(__signbitl(-INFINITY));
  assert(!__signbitl(INFINITY));
  return 0;
}
