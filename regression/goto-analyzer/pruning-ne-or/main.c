#include <assert.h>

int nondet();

int main()
{
  // The branch on which x1 != 1 is feasible.
  int x1 = nondet();
  __CPROVER_assume(x1 >= 0 && x1 <= 10);
  int n = 0;
  if(x1 == 1)
    n = 1;
  assert(n == 1);

  // x2 != 1 may hold.
  int x2 = nondet();
  __CPROVER_assume(x2 >= 0 && x2 <= 10);
  if(x2 != 1)
    assert(x2 == 2);

  // After assuming x3 != 3, the rest of the program is reachable.
  int x3 = nondet();
  __CPROVER_assume(x3 >= 0 && x3 <= 10);
  __CPROVER_assume(x3 != 3);
  assert(x3 == 4);

  // Both operands of the disjunction may hold: x4 is not pruned by either.
  int x4 = nondet();
  __CPROVER_assume(x4 >= 0 && x4 <= 10);
  int y4 = nondet();
  __CPROVER_assume(y4 >= 0 && y4 <= 10);
  __CPROVER_assume(x4 >= 5 || y4 >= 5);
  assert(x4 >= 5);

  // Only the first operand of the disjunction can hold, so x5 >= 5.
  int x5 = nondet();
  __CPROVER_assume(x5 >= 0 && x5 <= 10);
  int y5 = nondet();
  __CPROVER_assume(y5 >= 0 && y5 <= 10);
  __CPROVER_assume(x5 >= 5 || y5 > 20);
  assert(x5 >= 5);
}
