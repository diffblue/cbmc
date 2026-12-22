int a[4];
int set(int i)
{
  a[i] = 1;
  return 0;
}
int get(int j)
{
  return a[j];
}
int main(void)
{
  int i, j;
  __CPROVER_assume(i >= 0 && i < 4 && j >= 0 && j < 4);
  // a conflict exactly when i == j
  int r = set(i) + get(j);
  __CPROVER_assert(i == j || r == 0, "r == 0 unless the indices are equal");
  return r;
}
