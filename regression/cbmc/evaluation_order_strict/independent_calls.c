int a, b;
int f(void)
{
  a = 1;
  return a;
}
int g(void)
{
  b = 2;
  return b;
}
int main(void)
{
  int r = f() + g();
  __CPROVER_assert(r == 3, "r == 3");
  return 0;
}
