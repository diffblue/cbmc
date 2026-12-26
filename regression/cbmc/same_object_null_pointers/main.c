#include <assert.h>
#include <stddef.h>

unsigned nondet_unsigned(void);

int main(void)
{
  int *ip[2] = {NULL, NULL};
  char *cp[2] = {NULL, NULL};
  int x;
  int *xp[2] = {&x, &x};
  unsigned i = nondet_unsigned();
  __CPROVER_assume(i < 2);

  // the value sets of p and q both have just the null object, but it has the
  // type that the pointer points to: int for p, char for q
  int *p = ip[i];
  char *q = cp[i];
  assert(__CPROVER_same_object(p, q));
  assert(p == (int *)q);

  int *r = xp[i];
  assert(!__CPROVER_same_object(r, q));
  assert(__CPROVER_same_object(r, &x));

  return 0;
}
