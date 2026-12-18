#include <assert.h>
#include <float.h>
#include <math.h>
#include <stdarg.h>

// C11 6.5.2.2p6-7: arguments that match the ellipsis undergo the default
// argument promotions (integer promotions; float is promoted to double).

static double first_double(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  double v = va_arg(ap, double);
  va_end(ap);
  return v;
}

static int first_int(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  int v = va_arg(ap, int);
  va_end(ap);
  return v;
}

static double second_double(int n, ...)
{
  va_list ap;
  va_start(ap, n);
  (void)va_arg(ap, int);
  double v = va_arg(ap, double);
  va_end(ap);
  return v;
}

float nondet_float(void);
short nondet_short(void);

int main(void)
{
  float f = 0.5f;
  assert(first_double(1, f) == 0.5);

  short s = -3;
  assert(first_int(1, s) == -3);

  unsigned char c = 200;
  assert(first_int(1, c) == 200);

  _Bool b = 1;
  assert(first_int(1, b) == 1);

  char ch = 'x';
  assert(second_double(2, ch, f) == 0.5);

  float g = nondet_float();
  __CPROVER_assume(g > 1.0f && g < 2.0f);
  assert(first_double(1, g) == (double)g);

  short t = nondet_short();
  assert(first_int(1, t) == (int)t);

  // CPROVER primitives declared with an ellipsis are not variadic C
  // functions: their arguments must not be promoted. A float subnormal
  // would become a normal double.
  float tiny = FLT_MIN / 2.0f;
  assert(fpclassify(tiny) == FP_SUBNORMAL);
  assert(
    __CPROVER_fpclassify(
      FP_NAN, FP_INFINITE, FP_NORMAL, FP_SUBNORMAL, FP_ZERO, tiny) ==
    FP_SUBNORMAL);

  return 0;
}
