int d1, d2;
int *p = &d1, *q = &d2;

int f(int n)
{
  int a = n;
  if(n == 0)
    return 0;
  *q = n;
  return (a = *p) + f(n - 1);
}

int main(void)
{
  return f(2);
}
