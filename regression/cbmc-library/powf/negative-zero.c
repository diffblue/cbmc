#include <assert.h>
#include <errno.h>
#include <math.h>

int main(void)
{
  // C11 F.10.4.4: powf(-0, y) is +0 for y > 0 and +inf for y < 0 when y is
  // not an odd integer, with a pole error (ERANGE) for y < 0.
  errno = 0;
  float r = powf(-0.0f, 0.5f);
  assert(r == 0 && !signbit(r));
  assert(errno == 0);

  errno = 0;
  r = powf(-0.0f, -0.5f);
  assert(isinf(r) && r > 0);
  assert(errno == ERANGE);

  r = powf(-0.0f, 2.5f);
  assert(r == 0 && !signbit(r));

  r = powf(-0.0f, -2.5f);
  assert(isinf(r) && r > 0);
  return 0;
}
