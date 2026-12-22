int a[2], i;
int f(void)
{
  i = 1;
  return 5;
}
int main(void)
{
  // computing the address a[i] reads i, f writes it
  a[i] = f();
  return 0;
}
