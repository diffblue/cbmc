// Inline assembly that is not modeled may store any reachable object's address
// in the pointers stored in unions and in large arrays, which symbolic
// execution does not split into their pointers. Writing through these pointers
// after the statement may thus change y, although no pointer pointed to y.
int x, y;

union U
{
  int *p;
  char *q;
  long l;
} u;

struct S
{
  int a;
  union U u;
} s;

union V
{
  struct
  {
    int *p;
  } st;
  long l;
} v;

int *big[100];
union U unions[100];

int main(void)
{
  u.p = &x;
  s.u.p = &x;
  v.st.p = &x;
  big[5] = &x;
  unions[7].p = &x;
  asm volatile("cli" ::: "memory");
  y = 0;
  *u.p = 1;
  __CPROVER_assert(y == 0, "first member of a union"); // fails
  y = 0;
  *u.q = 1;
  __CPROVER_assert(y == 0, "second member of a union"); // fails
  y = 0;
  *s.u.p = 1;
  __CPROVER_assert(y == 0, "union in a struct"); // fails
  y = 0;
  *v.st.p = 1;
  __CPROVER_assert(y == 0, "struct in a union"); // fails
  y = 0;
  *big[3] = 1;
  __CPROVER_assert(y == 0, "large array"); // fails
  y = 0;
  *unions[9].p = 1;
  __CPROVER_assert(y == 0, "large array of unions"); // fails
  return 0;
}
