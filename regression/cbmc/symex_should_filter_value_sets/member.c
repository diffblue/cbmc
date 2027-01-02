// After `if(P == 0) return 0;` the value set of the pointer P no longer
// contains NULL, so symbolic execution decides the condition of the loop
// `while(P == 0)` and does not unwind it, also where P is a field of a
// field-sensitive object: a member, a member of a member, an array element at
// a constant index, or a member of such an element.
struct T
{
  int *p;
};
struct S
{
  int x;
  int *p;
  struct T t;
  int *a[2];
  struct T b[2];
};

struct S s;
_Bool nondet_bool(void);

int main(void)
{
  int i;
  int *ptr = nondet_bool() ? &i : 0;
#if defined(NESTED)
  s.t.p = ptr;
#  define P s.t.p
#elif defined(ELEMENT)
  s.a[1] = ptr;
#  define P s.a[1]
#elif defined(ELEMENT_MEMBER)
  s.b[1].p = ptr;
#  define P s.b[1].p
#else
  s.p = ptr;
#  define P s.p
#endif
  if(P == 0)
    return 0;
  unsigned k = 0;
  while(P == 0)
    ++k;
  __CPROVER_assert(k == 0u, "k is 0");
  return 0;
}
