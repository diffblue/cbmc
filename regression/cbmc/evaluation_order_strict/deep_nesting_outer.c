int x, cells[8];
int *p = &x;
int g(void)
{
  *p = 1;
  return 0;
}
int f(int n)
{
  if(n == 0)
    return *p;
  // f(n - 1) writes other elements of cells than this call does
  return f(n - 1) + (cells[n] = n);
}
int main(void)
{
  // the read of x in f(0), six levels deeper, conflicts with the write of x
  // in g
  return g() + f(6);
}
