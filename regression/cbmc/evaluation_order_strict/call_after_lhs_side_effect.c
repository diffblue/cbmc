int a[2], g1;
int f(void)
{
  g1 = 1;
  return 0;
}
int g(void)
{
  g1 = 2;
  return 5;
}
int main(void)
{
  // the call on the left and the call on the right are unordered
  a[f()] = g();
  return 0;
}
