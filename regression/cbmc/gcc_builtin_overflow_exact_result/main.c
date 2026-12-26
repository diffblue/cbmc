#include <assert.h>
#include <limits.h>

int nondet_int();

int main(void)
{
  // GCC's built-ins compute the result with infinite precision and check
  // whether it fits the type of the third argument, which here cannot
  // represent all values of the operands.
  unsigned char uc;
  unsigned u;
  long long ll;

  assert(__builtin_add_overflow_p(300, 0, (unsigned char)0));
  assert(__builtin_add_overflow(300, 0, &uc));
  assert(uc == 44);
  __builtin_add_overflow(301, 0, &uc);
  assert(uc == 45);
  assert(!__builtin_add_overflow(-1, 1, &u));
  assert(u == 0);
  assert(!__builtin_mul_overflow(-1, -1, &u));
  assert(u == 1);
  assert(__builtin_sub_overflow(0, 1, &u));
  assert(u == UINT_MAX);
  assert(__builtin_mul_overflow(-2, 3, &uc));
  assert(uc == 250);
  assert(!__builtin_sub_overflow_p(-1, INT_MIN, (unsigned)0));
  assert(__builtin_sub_overflow_p(INT_MIN, 1, (unsigned)0));

  // the type of the third argument can represent all values of the operands
  assert(!__builtin_add_overflow(INT_MAX, INT_MAX, &ll));
  assert(ll == 2ll * INT_MAX);
  assert(!__builtin_sub_overflow_p(INT_MIN, 1, (long long)0));

  int a = nondet_int();
  int b = nondet_int();
  long long exact = (long long)a + b;
  assert(__builtin_add_overflow(a, b, &uc) == (exact < 0 || exact > UCHAR_MAX));
  assert(uc == (unsigned char)exact);

  return 0;
}
