struct S
{
  int a[1];
};
struct T
{
  struct S s;
};
int main()
{
  int a[1], b[1];
  __CPROVER_assume(a[0] == b[0]);
  __CPROVER_assert(__CPROVER_equal(a, b), "arrays equal");
  __CPROVER_assert(__CPROVER_array_equal(a, b), "array_equal");

  int c[1][1], d[1][1];
  __CPROVER_assume(c[0][0] == d[0][0]);
  __CPROVER_assert(__CPROVER_equal(c, d), "nested arrays equal");

  struct S s, t;
  __CPROVER_assume(s.a[0] == t.a[0]);
  __CPROVER_assert(__CPROVER_equal(s, t), "structs equal");

  struct T u, v;
  __CPROVER_assume(u.s.a[0] == v.s.a[0]);
  __CPROVER_assert(__CPROVER_equal(u, v), "nested structs equal");

  struct S x[1], y[1];
  __CPROVER_assume(x[0].a[0] == y[0].a[0]);
  __CPROVER_assert(__CPROVER_equal(x, y), "arrays of structs equal");
  return 0;
}
