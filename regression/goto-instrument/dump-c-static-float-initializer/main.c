#include <assert.h>

// ISO 9899:2011 F.8.5: the initializers of objects with static storage
// duration are evaluated during translation
static double q = 1.0 / 4.0;
static float f = 3 * 0.5;
static float g = 2;

int main()
{
  assert(q == 0.25);
  assert(f == 1.5f);
  assert(g == 2.0f);
  return 0;
}
