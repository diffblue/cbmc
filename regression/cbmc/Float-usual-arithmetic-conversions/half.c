#include <assert.h>

int main(void)
{
#ifdef __FLT16_MANT_DIG__
  _Float16 h = 1;

  // An integer operand is converted to _Float16, and _Float16 is not
  // promoted, as with GCC 13 and Clang 18 (x86_64), which agree with C23
  // H.4.3. Both compilers evaluate _Float16 arithmetic in float on x86_64,
  // which CBMC does not model.
  assert(sizeof(h + 1) == sizeof(_Float16));
  assert(sizeof(1 + h) == sizeof(_Float16));
  assert(sizeof(h * 2u) == sizeof(_Float16));
  assert(sizeof(h > 0) == sizeof(int));
  assert(sizeof(-h) == sizeof(_Float16));
  assert(sizeof(+h) == sizeof(_Float16));
  assert(sizeof(1 ? h : 0) == sizeof(_Float16));

  // a standard floating type contains all values of _Float16
  assert(sizeof(h + 1.0f) == sizeof(float));
  assert(sizeof(h + 1.0) == sizeof(double));
#endif

  return 0;
}
