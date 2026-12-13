#include <stddef.h>

struct S
{
  int *p;
};

int a, b, c;
_Bool nondet_bool(void);

int main(void)
{
  struct S *s = NULL;
  // the object exists on one branch only, where its field is not a
  // constant: where the paths merge, the field's value set is the one of
  // that branch
  if(nondet_bool())
  {
    s = __CPROVER_allocate(sizeof(struct S), 0);
    s->p = nondet_bool() ? &a : &b;
  }
  else
  {
    a = 0;
  }
  if(s != NULL)
  {
    int *q = s->p;
    // decided from q's value set, which does not include c
    if(q == &c)
      __CPROVER_assert(0, "q does not point to c");
    __CPROVER_assert(q == &a || q == &b, "q points to a or b");
  }
  return 0;
}
