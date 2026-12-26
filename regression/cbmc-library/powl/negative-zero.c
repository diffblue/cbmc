#include <assert.h>
#include <errno.h>
#include <math.h>

int main(void)
{
  // C11 F.10.4.4: powl(-0, y) is +0 for y > 0 and +inf for y < 0 when y is
  // not an odd integer, with a pole error (ERANGE) for y < 0.
  errno = 0;
  long double r = powl(-0.0L, 0.5L);
  assert(r == 0 && !signbit(r));
  assert(errno == 0);

  errno = 0;
  r = powl(-0.0L, -0.5L);
  assert(isinf(r) && r > 0);
  assert(errno == ERANGE);

  r = powl(-0.0L, 2.5L);
  assert(r == 0 && !signbit(r));

  r = powl(-0.0L, -2.5L);
  assert(isinf(r) && r > 0);
  return 0;
}
