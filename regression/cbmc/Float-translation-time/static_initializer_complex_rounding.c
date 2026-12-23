#include <assert.h>

// The initializers of static objects round to nearest (ISO 9899:2011
// F.8.5), also in the arithmetic and conversions of complex numbers;
// execution here rounds downward (--round-to-minus-inf), which gives
// 0x1.555554p-2f for the float nearest to 1/3, where nearest gives
// 0x1.555556p-2f.
static _Complex double product = (1.0 + 2.0i) * 2.0;
static _Complex float third = 1.0 / 3.0;
static float real_third = (_Complex double)(1.0 / 3.0);

int main()
{
  assert(__real__ product == 2.0 && __imag__ product == 4.0);
  assert(__real__ third == 0x1.555556p-2f && __imag__ third == 0.0f);
  assert(real_third == 0x1.555556p-2f);
  return 0;
}
