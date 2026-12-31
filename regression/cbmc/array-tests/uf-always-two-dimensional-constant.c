int main(void)
{
  int a[2][2] = {{1, 1}, {1, 1}};
  unsigned i, j;
  __CPROVER_assume(i < 2 && j < 2);
  __CPROVER_assert(a[i][0] == 1, "a[i][0] is 1");
  __CPROVER_assert(a[i][j] == 1, "a[i][j] is 1");
  return 0;
}
