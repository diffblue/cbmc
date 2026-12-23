int x;

int f(int n)
{
  if(n == 0)
  {
    x = 1;
    return 0;
  }
  return f(n - 1) + x;
}

int main(void)
{
  return f(6);
}
