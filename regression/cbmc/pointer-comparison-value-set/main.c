char a[4];
char b[4];
int called;
_Bool nondet_bool();

int main()
{
  // one of two objects, at known offsets
  const void *p = nondet_bool() ? (const void *)&a[1] : (const void *)&b[2];
  if(p == &a[2])
    called = 1;
  if(p == &b[1])
    called = 2;

  // one of two elements of one array: the value set does not know the
  // offset, but another object or NULL cannot be equal to it
  const void *q = nondet_bool() ? &a[0] : &a[1];
  if(q == &b[0])
    called = 3;
  if(q == &b[3])
    called = 4;
  if(q == 0)
    called = 5;
  __CPROVER_assert(called == 0, "no comparison holds");

  // comparisons that may hold
  if(p == &b[2])
    called = 6;
  if(q == &a[1])
    called = 7;
  __CPROVER_assert(called == 0, "p may be &b[2] and q may be &a[1]");
  return 0;
}
