#include <assert.h>

int g1, g2, h;
int nondet_int(void);

int main(void)
{
  // q is top in the constants domain, so that a write through it may change
  // any object.
  int *q = nondet_int() ? &g1 : &h;
  q = nondet_int() ? q : &g2;

  // The write through q on the second branch.
  g1 = 1;
  if(nondet_int())
    g1 = 1;
  else
    *q = 5;
  assert(g1 == 1);

  // The write through q on the first branch.
  g2 = 1;
  if(nondet_int())
    *q = 5;
  else
    g2 = 1;
  assert(g2 == 1);
}
