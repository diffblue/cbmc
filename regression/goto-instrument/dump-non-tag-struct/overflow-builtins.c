#include <assert.h>
#include <limits.h>

int main()
{
  int a, b, r;
  if(!__builtin_add_overflow(a, b, &r))
    assert(r == a + b);
  else
    assert(a > 0 ? r < 0 : r >= 0);

  // keep the multiplication small for the SAT solver
  unsigned char u, v, w;
  __builtin_mul_overflow(u, v, &w);
  assert(w == (unsigned char)(u * v));

  _Bool o = __builtin_sub_overflow(a, b, &r);
  assert(o == (b < 0 ? a > INT_MAX + b : a < INT_MIN + b));
  assert(r == (int)((unsigned)a - (unsigned)b));

  // a type-specific variant that stores the result via a pointer
  unsigned x, y, z;
  unsigned *p = &z;
  __builtin_uadd_overflow(x, y, p);
  assert(z == x + y);

  return 0;
}
