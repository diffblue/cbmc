#include <assert.h>

// Arithmetic on complex numbers that C evaluates during translation rounds
// to nearest (ISO 9899:1999 F.7.2, ISO 9899:2011 F.8.5); execution here
// rounds downward (--round-to-minus-inf), under which 1 - 2^-30 is the
// float below 1 rather than 1.
_Static_assert(
  __real__((1.0 + 2.0i) * 2.0) == 2.0,
  "complex arithmetic is a constant expression");
static _Complex float d = (1.0f + 1.0fi) - 0x1p-30f;

int main()
{
  assert(__builtin_constant_p(__real__((1.0 + 2.0i) * 2.0)));
  assert(__real__ d == 1.0f && __imag__ d == 1.0f);

  float t = 0x1p-30f;
  _Complex float e = (1.0f + 1.0fi) - t;
  assert(__real__ e == 0x1.fffffep-1f);
  return 0;
}
