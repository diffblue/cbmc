#include <math.h>

double __builtin_nan(const char *);

int main()
{
  // A call with a string literal as argument is evaluated during
  // translation; this one is evaluated by the library model.
  const char *tag = "";
  double x = __builtin_nan(tag);
  __CPROVER_assert(__CPROVER_isnand(x), "__builtin_nan returns a NaN");
  __CPROVER_assert(!__CPROVER_signd(x), "__builtin_nan returns a positive NaN");
  return 0;
}
