#include <assert.h>

// Clang accepts a bit-precise integer as the scalar operand of vector
// operations (GCC does not); the value converts, not the padding bits.

#ifdef __GNUC__
typedef long long v2 __attribute__((vector_size(16)));
#endif

union U
{
  unsigned long long raw;
  unsigned _BitInt(37) u;
};

int main(void)
{
#ifdef __GNUC__
  union U un;
  un.raw = ~0ULL; // value 2^37 - 1, all padding bits set

  v2 v = {1, 2};
  v2 r = v + un.u;
  assert(r[0] == 0x2000000000LL);
  r = un.u + v;
  assert(r[1] == 0x2000000001LL);
  r = v;
  r += un.u;
  assert(r[0] == 0x2000000000LL);

  un.raw = 0xffffffe000000001ULL; // value 1, all padding bits set
  r = v << un.u;
  assert(r[1] == 4);
  r = v;
  r <<= un.u;
  assert(r[0] == 2);
#endif
  return 0;
}
