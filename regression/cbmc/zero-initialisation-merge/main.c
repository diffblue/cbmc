#include <assert.h>
#include <stdlib.h>

struct S
{
  int a;
  union
  {
    int i;
    char c[4];
  } u;
  int arr[3];
  struct S *next;
};

int nondet_int(void);

int main()
{
  struct S *s = calloc(1, sizeof(struct S));
  __CPROVER_assume(s != 0);
  if(nondet_int())
  {
    s->a = 1;
    s->arr[1] = 2;
  }
  // a field written on one branch only is zero on the other
  assert(s->a == 0 || s->a == 1);
  assert(s->a == 1 || s->arr[1] == 0);
  // fields never written
  assert(s->u.i == 0 && s->u.c[3] == 0);
  assert(s->arr[2] == 0);
  assert(s->next == 0);

  // an object allocated on one branch only
  struct S *t = 0;
  if(nondet_int())
  {
    t = calloc(1, sizeof(struct S));
    __CPROVER_assume(t != 0);
    t->arr[0] = 3;
  }
  if(t != 0)
  {
    assert(t->arr[0] == 3);
    assert(t->arr[1] == 0 && t->a == 0);
  }

  assert(s->a == 1); // fails: the first branch need not have been taken
  return 0;
}
