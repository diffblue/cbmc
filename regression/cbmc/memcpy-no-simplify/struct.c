#include <string.h>

struct S
{
  float f;
  double d;
};

int main()
{
  float one = 1.0f;
  double two = 2.0;

  struct S s;
  memcpy(&s.f, &one, sizeof(s.f));
  memcpy(&s.d, &two, sizeof(s.d));
  __CPROVER_assert(s.f == 1.0f && s.d == 2.0, "struct members");

  struct S t;
  memcpy(&t, &s, sizeof(t));
  __CPROVER_assert(t.f == 1.0f && t.d == 2.0, "whole struct");

  long double three = 3.0L;
  unsigned char bytes[sizeof(long double)];
  memcpy(bytes, &three, sizeof(long double));
  long double ld;
  memcpy(&ld, bytes, sizeof(long double));
  __CPROVER_assert(ld == 3.0L, "long double");

  return 0;
}
