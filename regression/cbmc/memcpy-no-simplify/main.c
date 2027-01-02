#include <string.h>

union U
{
  float f;
  unsigned u;
};

int main()
{
  // the bits of 1.0f and of 2.0
  unsigned one_bits = 0x3f800000u;
  unsigned long long two_bits = 0x4000000000000000ull;

  float f;
  memcpy(&f, &one_bits, 4);
  __CPROVER_assert(f == 1.0f, "float");

  double d;
  memcpy(&d, &two_bits, sizeof(d));
  __CPROVER_assert(d == 2.0, "double");

  // Copy two bytes at a time, which works with either byte order.
  float halves = 0.0f;
  memcpy(&halves, &f, 2);
  memcpy((char *)&halves + 2, (char *)&f + 2, 2);
  __CPROVER_assert(halves == 1.0f, "float copied in halves");

  union U u;
  memcpy(&u, &one_bits, sizeof(u));
  __CPROVER_assert(u.f == 1.0f, "union");

  float a[2];
  unsigned a_bits[2] = {0x3f800000u, 0x40000000u};
  memcpy(a, a_bits, sizeof(a));
  __CPROVER_assert(a[0] == 1.0f && a[1] == 2.0f, "array of floats");

  int i;
  memcpy(&i, &one_bits, sizeof(i));
  __CPROVER_assert(i == 0x3f800000, "int");

  unsigned n = sizeof(float);
  char vla[n];
  memcpy(vla, &one_bits, n);
  float from_vla;
  memcpy(&from_vla, vla, n);
  __CPROVER_assert(from_vla == 1.0f, "variable-length array");

  __CPROVER_assert(f == 2.0f, "float, expected to fail");

  return 0;
}
