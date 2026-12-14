#include <assert.h>
#include <limits.h>

int main(void)
{
  volatile unsigned zero = 0;
  volatile unsigned one = 1;
  unsigned neg_zero = -zero;
  unsigned neg_one = -one;

  assert(neg_zero == 0);
  assert(neg_one == UINT_MAX);
}
