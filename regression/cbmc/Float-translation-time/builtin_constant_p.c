#include <assert.h>

int main()
{
#ifdef __GNUC__
  // arithmetic constant expressions of floating type are constants, which
  // GCC evaluates at translation time
  assert(__builtin_constant_p(1.0 + 2.0));
  assert(__builtin_constant_p(1.0 / 3.0));
  assert(__builtin_constant_p((float)16777217));
#endif
  return 0;
}
