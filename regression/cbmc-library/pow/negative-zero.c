#include <assert.h>
#include <errno.h>
#include <math.h>

int main(void)
{
  // C11 F.10.4.4: pow(-0, y) is +0 for y > 0 and +inf for y < 0 when y is
  // not an odd integer, with a pole error (ERANGE) for y < 0.
  errno = 0;
  double r = pow(-0.0, 0.5);
  assert(r == 0 && !signbit(r));
  assert(errno == 0);

  errno = 0;
  r = pow(-0.0, -0.5);
  assert(isinf(r) && r > 0);
  assert(errno == ERANGE);

  r = pow(-0.0, 2.5);
  assert(r == 0 && !signbit(r));

  r = pow(-0.0, -2.5);
  assert(isinf(r) && r > 0);
  return 0;
}
