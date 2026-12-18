#include <limits.h>

int main()
{
  int x, y;
  __CPROVER_assume(x > 0 && x < 10 && y > 0 && y < 10);
  int big = INT_MAX;

  __CPROVER_assert(!__CPROVER_overflow_plus(x, y), "plus");
  __CPROVER_assert(!__CPROVER_overflow_plus(big, y), "plus overflows");
  __CPROVER_assert(!__CPROVER_overflow_minus(-big, y + 1), "minus overflows");
  __CPROVER_assert(!__CPROVER_overflow_mult(x, y), "mult");
  __CPROVER_assert(!__CPROVER_overflow_shl(x, 3), "shl");
  __CPROVER_assert(!__CPROVER_overflow_unary_minus(x), "unary minus");

  // the operation is in signed char, without promotion to int
  signed char c = 100;
  signed char d = 100;
  __CPROVER_assert(__builtin_add_overflow_p(c, d, (signed char)0), "char");

  return x * y;
}
