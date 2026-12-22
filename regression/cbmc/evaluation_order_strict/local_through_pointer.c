int set(int *p)
{
  *p = 1;
  return 0;
}
int main(void)
{
  int x = 0;
  int r = set(&x) + x;
  return r;
}
