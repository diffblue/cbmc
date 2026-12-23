#include <math.h>

int main()
{
  long double x = nanl("");
  __CPROVER_assert(__CPROVER_isnanld(x), "nanl returns a NaN");
  __CPROVER_assert(!__CPROVER_signld(x), "nanl returns a positive NaN");
  return 0;
}
