int x, other;
int *p = &x, *q = &other;
int f(int n)
{
  if(n == 0)
    // the write and the read of x are unordered
    return (*p = 1) + *p;
  // f(n - 1) and the read through q do not conflict
  return f(n - 1) + *q;
}
int main(void)
{
  // the expressions nest 8 deep
  return f(7);
}
