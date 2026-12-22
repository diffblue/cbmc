int a = 6, b = 1;
int k(void)
{
  b = 0;
  return 0;
}
int main(void)
{
  // a / b reads b, k writes it
  int r = a / b + k();
  return r;
}
