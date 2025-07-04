#include <assert.h>
#include <float.h>
#include <math.h>

int __signbit(double);
unsigned long long nondet_unsigned_long_long(void);

int main()
{
  assert(__signbit(-1.0));
  assert(!__signbit(1.0));
  assert(__signbit(-0.0));
  assert(!__signbit(0.0));
  assert(__signbit(-INFINITY));
  assert(!__signbit(INFINITY));

  // any value, including a NaN with its sign bit set
  union
  {
    double d;
    unsigned long long u;
  } x;
  x.u = nondet_unsigned_long_long();
  assert(!!__signbit(x.d) == (x.u >> 63));
  return 0;
}
