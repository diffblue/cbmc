#include <assert.h>

int main(void)
{
#ifdef __GNUC__
  // types are compatible if they are the same (C23 6.2.7p1); GCC and Clang
  // also distinguish complex types whose real types have the same width
  assert(!__builtin_types_compatible_p(_Complex long, _Complex long long));
  assert(!__builtin_types_compatible_p(_Complex char, _Complex signed char));
  assert(!__builtin_types_compatible_p(
    _Complex unsigned long, _Complex unsigned long long));
  assert(__builtin_types_compatible_p(_Complex long, long _Complex int));

  _Complex long cl = 0;
  _Complex long long cll = 0;
  // clang-format off
  assert(_Generic(cl, _Complex long: 1, _Complex long long: 2) == 1);
  assert(_Generic(cll, _Complex long: 1, _Complex long long: 2) == 2);
  // clang-format on
#endif

  return 0;
}
