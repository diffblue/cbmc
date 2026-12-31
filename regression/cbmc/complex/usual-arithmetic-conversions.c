#include <assert.h>

int main(void)
{
#ifdef __GNUC__
  // The result types agree with GCC 13 and Clang 18 (x86_64).
  _Complex char cc = 100;
  _Complex short cs = 1;
  _Complex float cf = 1;
  _Complex double cd = 1;
  char c = 100;
  float f = 1;
  double d = 1;
  long double ld = 1;

  // operands of the same complex type are not converted
  assert(sizeof(cc + cc) == sizeof(_Complex char));

  // otherwise, the integer promotions apply to complex integer types
  assert(sizeof(cc + c) == 2 * sizeof(int));
  assert(sizeof(cc + 1) == 2 * sizeof(int));
  assert(__real__(cc + c) == 200);

  // the common real type of both operands' real types
  assert(sizeof(cf + d) == sizeof(_Complex double));
  assert(sizeof(cf + 0.5) == sizeof(_Complex double));
  assert(sizeof(cd + cf) == sizeof(_Complex double));
  assert(sizeof(cf + ld) == sizeof(_Complex long double));
  assert(sizeof(cf + 1) == sizeof(_Complex float));
  assert(sizeof(cf + cc) == sizeof(_Complex float));
  assert(sizeof(cs + f) == sizeof(_Complex float));
  assert(__real__(cf + 0.1) == 1 + 0.1);

  // a 34-bit exponent: 2^-2048 is not converted to float, whose values do
  // not include it
  __CPROVER_floatbv[40][5] tiny = 0.5;
  for(int i = 0; i < 11; ++i)
    tiny = tiny * tiny;
  assert(__real__(cf * 0 + tiny) > 0);
#endif

  return 0;
}
