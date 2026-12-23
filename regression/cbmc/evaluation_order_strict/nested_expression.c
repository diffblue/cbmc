int x, y;
int h(void)
{
  return x;
}
int k(void)
{
  y = 1;
  return 0;
}
int f(void)
{
  // an expression with unordered evaluations of its own
  return h() + k();
}
int g(void)
{
  x = 1;
  return 0;
}
int main(void)
{
  // g writes x, which h reads within f
  int r = f() + g();
  return r;
}
