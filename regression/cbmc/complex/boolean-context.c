#include <assert.h>

int main(void)
{
#ifdef __GNUC__
  // a complex value is true unless both parts are zero
  _Complex double d = 1.0i;
  _Complex int i = 1i;
  int taken = 0;
  if(d)
    taken = 1;
  assert(taken);
  assert(i ? 1 : 0);
  assert(!!d && !!i);
  assert(d && i);
#endif

  return 0;
}
