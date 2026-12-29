#include <math.h>

float __builtin_nanf(const char *);

int main()
{
  // A call with a string literal as argument is evaluated during
  // translation; this one is evaluated by the library model.
  const char *tag = "";
  float x = __builtin_nanf(tag);
  __CPROVER_assert(__CPROVER_isnanf(x), "__builtin_nanf returns a NaN");
  __CPROVER_assert(
    !__CPROVER_signf(x), "__builtin_nanf returns a positive NaN");
  return 0;
}
