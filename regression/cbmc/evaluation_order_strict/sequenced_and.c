int main(void)
{
  int a[4] = {1, 2, 3, 4};
  int i = 0, n = 3, sum = 0;
  // && sequences its operands: the read of i after i++ is not a conflict
  while(i++ < n && a[i] > 0)
    sum += a[i];
  __CPROVER_assert(sum == 9, "sum == 9");
  return 0;
}
