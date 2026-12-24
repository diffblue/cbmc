#include <assert.h>
#include <math.h>

int main(void)
{
  double x;
  __CPROVER_assume(x >= 4.0 && x <= 4.0);
  double r = sqrt(x);
  assert(r != 2.0);
  return 0;
}
