int f(int v)
{
  return v;
}
int main(void)
{
  int x = 0;
  // the side effect of x++ is sequenced before the body of f
  int r = f(x++);
  // but not before the read of x in the other operand
  int s = f(x++) + x;
  return r + s;
}
