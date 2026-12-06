struct S
{
  int a[1];
};
int main()
{
  int a[1], b[1];
  __CPROVER_assert(__CPROVER_equal(a, b), "a[0] and b[0] may differ");
  __CPROVER_assert(!__CPROVER_equal(a, b), "a[0] and b[0] may be equal");

  struct S s, t;
  __CPROVER_assert(__CPROVER_equal(s, t), "s.a[0] and t.a[0] may differ");
  __CPROVER_assert(!__CPROVER_equal(s, t), "s.a[0] and t.a[0] may be equal");
  return 0;
}
