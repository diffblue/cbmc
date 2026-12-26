#include <math.h>

int main()
{
  float x = nanf("");
  __CPROVER_assert(__CPROVER_isnanf(x), "nanf returns a NaN");
  __CPROVER_assert(!__CPROVER_signf(x), "nanf returns a positive NaN");
  return 0;
}
