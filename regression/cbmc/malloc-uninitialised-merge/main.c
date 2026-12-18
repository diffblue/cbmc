#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
int main()
{
  int *p = malloc(sizeof(int));
  __CPROVER_assume(p != 0);
  if(nondet_int())
    *p = 1;
  // fails: *p is not initialised when the branch is not taken
  assert(*p == 1);
}
