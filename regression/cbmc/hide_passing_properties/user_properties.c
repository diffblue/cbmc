int main(void)
{
  int a[4];
  int i;
  __CPROVER_assume(i >= 0 && i < 4);
  a[i] = 1;
  __CPROVER_assert(a[i] == 1, "stored value");
  __CPROVER_assert(i < 4, "index in range");
  return 0;
}
