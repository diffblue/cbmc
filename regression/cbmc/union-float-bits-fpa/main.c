#include <assert.h>
#include <math.h>
#include <stdint.h>

union float_bits
{
  float f;
  uint32_t u;
};

struct float_and_int
{
  float f;
  int32_t i;
};

union struct_bytes
{
  struct float_and_int s;
  uint8_t bytes[8];
};

int main()
{
  float x;
  __CPROVER_assume(x == x); // NaN has no sign in the SMT-LIB FPA theory

  // The bits of a nondeterministic float, via a union literal.
  union float_bits a = {x};
  assert(((a.u >> 31) != 0) == (signbit(x) != 0));

  // signbit reads the bits through a union as well.
  assert((signbit(x) != 0) == (x < 0 || (x == 0 && 1 / x < 0)));

  // A float member of a struct, read back as bytes.
  float y;
  __CPROVER_assume(y == 1.0f);
  union struct_bytes b;
  b.s.f = y;
  b.s.i = 0;
  assert(b.bytes[3] == 0x3f && b.bytes[2] == 0x80); // 1.0f is 0x3f800000

  return 0;
}
