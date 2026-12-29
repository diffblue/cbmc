// A struct with a two-dimensional array member, written at a non-constant
// index and then copied as a whole.
struct M
{
  int a[2][2];
  int i;
};

struct T
{
  int a[2][2][2];
};

int main(void)
{
  struct M m;
  unsigned j;
  __CPROVER_assume(j < 2);
  m.a[j][1] = 2;
  __CPROVER_assert(m.a[j][1] == 2, "element written");

  struct M n = m;
  __CPROVER_assert(n.a[j][1] == 2, "element of the copy");
  __CPROVER_assert(n.a[j][0] == 2, "element not written");

  struct T t;
  unsigned k;
  __CPROVER_assume(k < 2);
  t.a[k][1][k] = 3;
  struct T u = t;
  __CPROVER_assert(u.a[k][1][k] == 3, "element of a three-dimensional array");

  return 0;
}
