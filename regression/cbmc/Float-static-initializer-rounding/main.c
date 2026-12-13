#include <assert.h>

// ISO 9899:2011 F.8.5: static objects are initialized at translation
// time, with the default rounding direction, to nearest (F.8.2);
// automatic ones at execution time, with the current direction, here
// upward (--round-to-plus-inf)
static double d = 1.0 + 0x1p-60;
static float f = 16777217;

int main()
{
  double e = 1.0 + 0x1p-60;
  float g = 16777217;
  assert(d == 1.0);
  assert(f == 16777216.0f);
  assert(e > 1.0);
  assert(g == 16777218.0f);
  return 0;
}
