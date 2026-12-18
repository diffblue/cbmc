#include <assert.h>

#ifndef __GNUC__
_Bool __builtin_add_overflow();
_Bool __builtin_add_overflow_p();
#endif

int main(void)
{
  // GCC's overflow built-ins check against the width of a bit-precise type
  _BitInt(4) r;
  assert(__builtin_add_overflow((_BitInt(4))7, (_BitInt(4))1, &r));
  assert(r == -8);
  assert(!__builtin_add_overflow((_BitInt(4))3, (_BitInt(4))1, &r));
  assert(r == 4);
  assert(__builtin_add_overflow_p((_BitInt(4))7, 1, (_BitInt(4))0));
  assert(!__builtin_add_overflow_p((_BitInt(4))6, 1, (_BitInt(4))0));
  return 0;
}
