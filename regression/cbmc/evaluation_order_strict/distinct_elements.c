int a[2];
int f(void)
{
  a[0] = 1;
  return 0;
}
int g(void)
{
  return a[1];
}
int main(void)
{
  // a[0] and a[1] are different objects (C11 3.14)
  int r = f() + g();
  __CPROVER_assert(r == 0, "r == 0");
  return 0;
}
