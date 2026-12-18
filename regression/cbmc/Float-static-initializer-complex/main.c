#include <assert.h>

// Static initializers that use arithmetic on complex numbers
static _Complex double z = 1.0 + 2.0i;
static _Complex double w = (1.0 + 2.0i) * 2.0;
static double r = __real__((1.0 + 2.0i) * 2.0);

int main()
{
  assert(__real__ z == 1.0);
  assert(__imag__ z == 2.0);
  assert(__real__ w == 2.0);
  assert(__imag__ w == 4.0);
  assert(r == 2.0);
  return 0;
}
