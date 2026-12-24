#include <assert.h>

// C has no negative literals: the operands of these operations, which are
// evaluated during translation, are a negation and a sum
static double q = -1.0 / 4.0;
static float f = (float)-0.5 * 3;
static double d = (double)(1 + 2) / 4.0;

int main()
{
  assert(q == -0.25);
  assert(f == -1.5f);
  assert(d == 0.75);
  return 0;
}
