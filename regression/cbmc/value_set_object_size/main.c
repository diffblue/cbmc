#include <assert.h>
#include <stddef.h>

unsigned nondet_unsigned(void);

struct S
{
  int a;
  char b[8];
};

int main(void)
{
  char a[10], b[10], c[20];
  struct S s;
  unsigned i = nondet_unsigned();
  __CPROVER_assume(i < 2);

  // two objects of the same size: the value set gives the object size and
  // shows that p is not an invalid pointer
  char *ps[2] = {a, b + 1};
  char *p = ps[i];
  assert(__CPROVER_OBJECT_SIZE(p) == 10);
  assert(!__CPROVER_is_invalid_pointer(p));

  // one object at two offsets: the object size does not depend on the offset
  char *qs[2] = {s.b, s.b + 3};
  char *q = qs[i];
  assert(__CPROVER_OBJECT_SIZE(q) == sizeof(struct S));
  assert(!__CPROVER_is_invalid_pointer(q));

  // objects of different sizes
  char *rs[2] = {a, c};
  char *r = rs[i];
  assert(__CPROVER_OBJECT_SIZE(r) == 10 || __CPROVER_OBJECT_SIZE(r) == 20);
  assert(__CPROVER_OBJECT_SIZE(r) == 10);

  // the null object has no size of its own, whatever the type of the pointer
  int *ns[2] = {NULL, NULL};
  int *n = ns[i];
  assert(__CPROVER_OBJECT_SIZE(n) == sizeof(int));

  return 0;
}
