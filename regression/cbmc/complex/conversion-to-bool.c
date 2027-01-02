#include <assert.h>

int main(void)
{
#ifdef __GNUC__
  // the result is 0 only if both parts are zero
  _Complex double d = 1.0i;
  _Complex int i = 1i;
  _Bool from_d = d;
  _Bool from_i;
  from_i = i;
  assert(from_d && from_i);
  assert((_Bool)d && (_Bool)i);
  assert(!(_Bool)(0 * d));
#endif

  return 0;
}
