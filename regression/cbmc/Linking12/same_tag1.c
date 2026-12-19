struct A
{
  int x;
};

struct S
{
  union
  {
    struct A *p;
    int *q;
  } u;
};

char get(void);

int main(void)
{
  struct A a = {7};
  struct S s;
  s.u.p = &a;
  __CPROVER_assert(s.u.p->x == 7, "x");
  __CPROVER_assert(get() == 'd', "get");
  return 0;
}
