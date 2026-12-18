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

  // a second used result of the same type as the first one: the temporaries
  // that hold the two results have the same struct type
  int s;
  _Bool o_add = __builtin_add_overflow(b, a, &s);
  assert(o_add == (a > 0 ? b > INT_MAX - a : b < INT_MIN - a));
  assert(s == (int)((unsigned)a + (unsigned)b));

  // operands whose types differ from the type of the result, which goto
  // conversion casts the operands to
  long l;
  signed char c;
  _Bool o_mixed = __builtin_add_overflow(a, l, &c);
  assert(c == (signed char)((unsigned long)a + (unsigned long)l));

  return 0;
}
