#include <math.h>

double __builtin_nan(const char *);

int main()
{
  double x = __builtin_nan("");
  __CPROVER_assert(__CPROVER_isnand(x), "__builtin_nan returns a NaN");
  __CPROVER_assert(!__CPROVER_signd(x), "__builtin_nan returns a positive NaN");
  return 0;
}
