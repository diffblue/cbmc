#include <assert.h>
#include <math.h>

int main(void)
{
  // the storage padding of a nondeterministic long double is unconstrained
  long double x;
  __CPROVER_assume(x == 0.25L);
  assert(rintl(x) == 0.0L);
  assert(nearbyintl(x) == 0.0L);
  assert(__CPROVER_round_to_integralld(x, 2) == 1.0L);
  return 0;
}
