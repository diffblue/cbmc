void f(int *p);

int g(int x)
{
  int y = x;
  f(&y);
  return y;
}

int main()
{
  int x;
  int r = g(x);
  __CPROVER_assert(r != 0, "r is not 0");
  return 0;
}
