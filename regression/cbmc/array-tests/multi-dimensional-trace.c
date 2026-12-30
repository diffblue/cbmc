// The trace shows the values of arrays of arrays that are written at symbolic
// indices. All values are determined, hence the same for all back ends.
int main(void)
{
  int a[2][3] = {{1, 2, 3}, {4, 5, 6}};
  int b[2][2][2] = {{{1, 2}, {3, 4}}, {{5, 6}, {7, 8}}};
  unsigned i, j;
  __CPROVER_assume(i == 1 && j == 0);
  a[i][j] = 10;
  a[j][i + 1] = 11;
  b[i][j][i] = 12;
  __CPROVER_assert(a[i][j] + b[i][j][i] != 22, "expected to fail");
  return 0;
}
