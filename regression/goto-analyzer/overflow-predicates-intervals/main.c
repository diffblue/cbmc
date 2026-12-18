#include <limits.h>

int nondet_int();
unsigned nondet_unsigned();

int main()
{
  int x = nondet_int();
  int y = nondet_int();
  __CPROVER_assume(x > 0 && x < 10);
  __CPROVER_assume(y > 0 && y < 10);
  int a = x + y;
  int b = x - y;
  int c = x * y;

  unsigned u = nondet_unsigned();
  unsigned v = nondet_unsigned();
  __CPROVER_assume(u >= 10 && u <= 20);
  __CPROVER_assume(v <= 10);
  unsigned d = u + v;
  unsigned e = u - v;
  unsigned f = u * v;

  __CPROVER_assert(!__CPROVER_overflow_shl(x, 2), "shl");
  __CPROVER_assert(!__CPROVER_overflow_unary_minus(x), "unary minus");

  int big = nondet_int();
  __CPROVER_assume(big >= INT_MAX - 1);
  __CPROVER_assert(!__CPROVER_overflow_plus(big, 2), "always overflows");
  __CPROVER_assert(!__CPROVER_overflow_plus(big, y), "may overflow");

  // the interval of the distance alone decides this
  int distance = nondet_int();
  __CPROVER_assume(distance >= -3 && distance <= -1);
  __CPROVER_assert(!__CPROVER_overflow_shl(big, distance), "negative distance");

  return 0;
}
