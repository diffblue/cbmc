#include <assert.h>

// e has a complex type whose real type has the size of T and is an integer
// type (1) or not (0)
#define HAS_REAL_TYPE(e, T, is_integer)                                        \
  (sizeof(e) == 2 * sizeof(T) &&                                               \
   ((__typeof__(__real__(e)))1 / 2 == 0) == (is_integer))

int main(void)
{
#ifdef __GNUC__
  // The result types agree with GCC 13 and Clang 18 (x86_64).
  _Complex char cc = 1;
  _Complex int ci = 1;
  _Complex unsigned cu = 1;
  _Complex long cl = 1;
  float f = 1;

  // the common real type of both operands' real types
  assert(HAS_REAL_TYPE(ci + 0.5, double, 0));
  assert(HAS_REAL_TYPE(ci + f, float, 0));
  assert(HAS_REAL_TYPE(cl + 1.0f, float, 0));
  assert(HAS_REAL_TYPE(ci + 1L, long, 1));
  assert(HAS_REAL_TYPE(ci * 2LL, long long, 1));
  assert(HAS_REAL_TYPE(cu + 1L, long, 1));
  assert((__typeof__(__real__(ci + 1u)))(-1) > 0);
  assert(HAS_REAL_TYPE(cc + ci, int, 1));
  assert(HAS_REAL_TYPE(ci + cl, long, 1));
  assert((__typeof__(__real__(cu + ci)))(-1) > 0);

  assert(__real__(ci + 0.5) == 1.5);
  assert(__real__(ci + 0.5f) == 1.5f);
  assert(__real__(ci + 0x100000000LL) == 0x100000001LL);
#endif

  return 0;
}
