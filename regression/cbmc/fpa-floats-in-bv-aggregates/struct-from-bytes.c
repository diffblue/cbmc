// Structs with float members that are rebuilt from their bytes when a byte
// at a non-constant offset is written. Lowering the byte update yields a
// struct expression whose float members are bit-wise conversions of bytes.
#include <stddef.h>
#include <stdint.h>
#include <string.h>

struct S
{
  float f;
  double d;
};

struct N
{
  _Bool b[2];
  struct S s;
};

int main(void)
{
  // 2.0 has a single non-zero byte, so zeroing one of its bytes yields 2.0
  // or 0.0, whatever the byte order.
  struct S s = {1.0f, 2.0};
  unsigned i;
  __CPROVER_assume(i >= offsetof(struct S, d) && i < sizeof(struct S));
  ((unsigned char *)&s)[i] = 0;
  __CPROVER_assert(s.f == 1.0f, "float member unchanged");
  __CPROVER_assert(s.d == 2.0 || s.d == 0.0, "double member updated");

  struct N n = {{1, 0}, {1.0f, 2.0}};
  unsigned j;
  __CPROVER_assume(
    j >= offsetof(struct N, s) + offsetof(struct S, d) && j < sizeof(struct N));
  ((unsigned char *)&n)[j] = 0;
  __CPROVER_assert(
    n.b[0] && !n.b[1] && n.s.f == 1.0f, "members of a nested struct unchanged");

  struct S a[2] = {{1.0f, 2.0}, {3.0f, 4.0}};
  unsigned k;
  __CPROVER_assume(k >= offsetof(struct S, d) && k < sizeof(struct S));
  ((unsigned char *)a)[k] = 0;
  __CPROVER_assert(
    a[0].f == 1.0f && a[1].f == 3.0f && a[1].d == 4.0,
    "members of an array of structs unchanged");

  // The bits of a non-deterministic float member survive the update.
  float x;
  // SMT-LIB has a single NaN, whose bits are not determined
  __CPROVER_assume(x == x);
  s.f = x;
  ((unsigned char *)&s)[i] = 0;
  uint32_t bits_x, bits_f;
  memcpy(&bits_x, &x, sizeof(float));
  memcpy(&bits_f, &s.f, sizeof(float));
  __CPROVER_assert(bits_x == bits_f, "bits of a float member unchanged");

  // Zeroing a non-zero byte of 1.0f changes it.
  s.f = 1.0f;
  unsigned m;
  __CPROVER_assume(m < sizeof(float));
  ((unsigned char *)&s)[m] = 0;
  __CPROVER_assert(s.f == 1.0f, "float member with a zeroed byte");

  return 0;
}
