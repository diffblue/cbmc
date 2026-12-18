#include <limits.h>

int nondet_int();

int main()
{
  int x = nondet_int();
  int d = nondet_int();

  if(d < 0)
  {
    __CPROVER_assert(!__CPROVER_overflow_shl(x, d), "negative distance");
  }
  else if(d > 32)
  {
    __CPROVER_assert(
      __CPROVER_overflow_shl(x, d) == (x != 0), "distance beyond the width");
  }
  else
  {
    __int128 exact = (__int128)x * ((__int128)1 << d);
    __CPROVER_assert(
      __CPROVER_overflow_shl(x, d) == (exact < INT_MIN || exact > INT_MAX),
      "exact result");
  }

  // constant operands are folded by the simplifier
  __CPROVER_assert(!__CPROVER_overflow_shl(1, -1), "constant");

  return 0;
}
