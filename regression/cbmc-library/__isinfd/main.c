#include <assert.h>
#include <float.h>
#include <math.h>

// NetBSD's math.h implements isinf with this function
int __isinfd(double);

int main()
{
  assert(!__isinfd(DBL_MAX));
  assert(__isinfd(INFINITY));
  assert(__isinfd(-INFINITY));
  assert(!__isinfd(NAN));
  return 0;
}
