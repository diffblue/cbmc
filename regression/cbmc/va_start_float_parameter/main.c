#include <assert.h>
#include <stdarg.h>

// ISO C (C11 7.16.1.4p4) leaves va_start undefined when the last named
// parameter has a type that changes under the default argument promotions,
// such as float. GCC and Clang accept it, and some generated code uses it.
// CBMC must not promote the second argument of __builtin_va_start, which must
// remain the parameter itself.
static double after_float(float x, ...)
{
  va_list ap;
  va_start(ap, x);
  double v = va_arg(ap, double);
  va_end(ap);
  return v;
}

int main(void)
{
  float f = 0.5f;
  assert(after_float(1.0f, f) == 0.5);
  return 0;
}
