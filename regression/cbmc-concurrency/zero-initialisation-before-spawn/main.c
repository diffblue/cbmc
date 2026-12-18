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
};

void reader(struct S *s)
{
  assert(s->u.i == 0 && s->u.c[2] == 0); // never written
  assert(s->arr[2] == 0);                // never written
  assert(s->arr[1] == 2);                // written before the spawn
  assert(s->a == 0 || s->a == 1);        // written after the spawn
  assert(s->a == 1);                     // fails: the thread may run first
}

int main()
{
  struct S *s = calloc(1, sizeof(struct S));
  __CPROVER_assume(s != 0);
  s->arr[1] = 2;
__CPROVER_ASYNC_1:
  reader(s);
  s->a = 1;
  return 0;
}
