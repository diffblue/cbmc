#include <limits.h>

int nondet_int();

int main()
{
  int x = nondet_int();
  int y = nondet_int();
  __CPROVER_assume(y != 0);
  int r;

  int minus_one = -1;
  r = INT_MIN / minus_one;

  r = x / y;

  // near misses
  int minus_two = -2;
  r = INT_MIN / minus_two;
  int hundred = 100;
  r = hundred / minus_one;

  // the case is excluded
  int z = nondet_int();
  __CPROVER_assume(z != 0 && z != -1);
  r = x / z;

  return r;
}
