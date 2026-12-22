// Each call of f has its own x; the write of x in the inner call is to a
// different object than the write of x in the outer call, so no conflict.
// The store through q keeps static pruning from removing the checks.
int other;
int *q = &other;
int f(int n)
{
  int x;
  if(n == 0)
    return 0;
  *q = n;
  return (x = n) + f(n - 1);
}
int main(void)
{
  return f(2);
}
