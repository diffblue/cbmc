#include <stdlib.h>
int x;
int check(int *p)
{
  if(!p)
    exit(1);
  return 0;
}
int use(int *p)
{
  return *p;
}
int main(void)
{
  int *p = __VERIFIER_nondet_int() ? &x : 0;
  // calling use first dereferences NULL
  int r = check(p) + use(p);
  return r;
}
