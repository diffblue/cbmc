#include <math.h>

int main(void)
{
  // both signs of zero and of infinity
  float x;
  float y;
  __CPROVER_assume(x == 0.0f && isinf(y));
  float r1 = x * y;
  float r2 = y * x;

  float nzero = -0.0f;
  float pinf = INFINITY;
  float r3 = nzero * pinf;

  return 0;
}
