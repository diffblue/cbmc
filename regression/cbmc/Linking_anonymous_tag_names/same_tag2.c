// struct A has a different body here than in same_tag1.c, so the two struct A,
// the anonymous unions that refer to them, and the two struct S are different
// types, even though the names of the anonymous unions do not include the
// bodies of struct A.
struct A
{
  char c;
};

struct S
{
  union
  {
    struct A *p;
    int *q;
  } u;
};

char get(void)
{
  struct A b = {'d'};
  struct S s;
  s.u.p = &b;
  __CPROVER_assert(s.u.p->c == 'd', "c");
  return s.u.p->c;
}
