#include <assert.h>

// an anonymous member whose struct type has __CPROVER_bool components, which
// take one bit each
struct S
{
  struct
  {
    __CPROVER_bool b1, b2, b3, b4, b5, b6, b7, b8;
    char c;
  };
  char d;
};

union U
{
  struct S s;
  unsigned char bytes[3];
};

int main()
{
  union U u;
  u.s.d = 42;
  // d is at offset 2
  assert(u.bytes[2] == 42);
  u.bytes[2] = 0;
  // fails
  assert(u.s.d == 42);
  return 0;
}
