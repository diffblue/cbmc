char a[8];
int i;

int w(void)
{
  a[i] = 1;
  return 0;
}

int r(void)
{
  return a[i];
}

int main(void)
{
  __CPROVER_assume(i >= 0 && i < 8);
  // the write in w and the read in r access the same element
  return w() + r();
}
