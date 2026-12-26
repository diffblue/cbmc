#include <math.h>

int main()
{
  double x = nan("");
  __CPROVER_assert(__CPROVER_isnand(x), "nan returns a NaN");
  __CPROVER_assert(!__CPROVER_signd(x), "nan returns a positive NaN");
  return 0;
}
