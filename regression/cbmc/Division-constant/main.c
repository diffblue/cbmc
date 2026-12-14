#include <assert.h>

// Division of a nondeterministic value by constants. The divider multiplies
// the (fresh) quotient by the divisor; with a constant divisor only the
// partial products for the set bits of the divisor are needed.

#define CHECK(T, C)                                                            \
  do                                                                           \
  {                                                                            \
    T x;                                                                       \
    T q = x / (T)(C);                                                          \
    T r = x % (T)(C);                                                          \
    assert(r < (T)(C));                                                        \
    assert((T)(q * (T)(C) + r) == x);                                          \
    assert(q <= x);                                                            \
  } while(0)

int main()
{
  CHECK(unsigned char, 1);
  CHECK(unsigned char, 2);
  CHECK(unsigned char, 7);
  CHECK(unsigned char, 64);
  CHECK(unsigned char, 255);
  CHECK(unsigned short, 1);
  CHECK(unsigned short, 1024);
  CHECK(unsigned short, 10007);
  CHECK(unsigned int, 3);
  CHECK(unsigned int, 8);
  CHECK(unsigned int, 7);
  CHECK(unsigned int, 0x80000000u);
  CHECK(unsigned int, 4000000007u);

  // the partial products of the (constant) divisor must not hide overflow
  unsigned y;
  assert(y / 1 == y);
  assert(y % 1 == 0);
  assert(y / 4 == (y >> 2));
  assert(y % 4 == (y & 3));
  unsigned z;
  __CPROVER_assume(z >= 700);
  assert(z / 7 >= 100);
  return 0;
}
