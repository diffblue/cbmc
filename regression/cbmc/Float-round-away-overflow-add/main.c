#include <float.h>
int main()
{
  __CPROVER_rounding_mode = 4; // ROUND_TO_AWAY
  float x, z;
  __CPROVER_assume(x >= FLT_MAX && x <= FLT_MAX);
  __CPROVER_assume(z >= FLT_MAX && z <= FLT_MAX);
  float y = x + z;
  __CPROVER_assert(__CPROVER_isinff(y) && y > 0, "overflow gives +infinity");
}
