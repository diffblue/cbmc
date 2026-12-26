int main()
{
  int a[1000000000][0], b[1000000000][0];
  __CPROVER_assert(__CPROVER_equal(a, b), "equal");
  return 0;
}
