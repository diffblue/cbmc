int main(void)
{
  unsigned n, i, k, j1, j2;
  __CPROVER_assume(n > 0 && n < 100 && i < 7 && k < n && j1 < 7 && j2 < n);
  int a[7][n];
  a[i][k] = 5;
  if(j1 == i && j2 == k)
    __CPROVER_assert(a[j1][j2] == 5, "written element is read back");
  __CPROVER_assert(a[j1][j2] == 5, "WRONG (must FAIL)");
  return 0;
}
