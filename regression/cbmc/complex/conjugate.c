#include <assert.h>

int main(void)
{
#ifdef __GNUC__
  // GCC and Clang: ~ on a complex value is its complex conjugate
  _Complex double d = 7.0 + 5.0i;
  _Complex int i = 7 + 5i;
  _Complex double cd = ~d;
  _Complex int ci = ~i;
  assert(__real__ cd == 7.0 && __imag__ cd == -5.0);
  assert(__real__ ci == 7 && __imag__ ci == -5);
#endif

  return 0;
}
