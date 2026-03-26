struct B
{
  _Bool f;
  int a[3];
};
struct N
{
  struct B b[2];
};
unsigned nondet_u();
int main()
{
  struct N n;
  unsigned i = nondet_u();
  __CPROVER_assume(i < 2);
  n.b[i].a[0] = 42;
  __CPROVER_assert(n.b[i].a[0] == 42, "nested");
  return 0;
}
