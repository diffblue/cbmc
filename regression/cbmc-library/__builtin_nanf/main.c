#include <math.h>

float __builtin_nanf(const char *);

int main()
{
  float x = __builtin_nanf("");
  __CPROVER_assert(__CPROVER_isnanf(x), "__builtin_nanf returns a NaN");
  __CPROVER_assert(
    !__CPROVER_signf(x), "__builtin_nanf returns a positive NaN");
  return 0;
}
