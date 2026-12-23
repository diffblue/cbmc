int x, y, z;
int other(void)
{
  z = 1;
  return 0;
}
int writes_x(void)
{
  x = 2;
  return 0;
}
int main(void)
{
  // the call may run between the two assignments; it touches neither
  int r = (x = 1, y = x) + other();
  // this one writes x
  int s = (x = 1, y = x) + writes_x();
  return r + s;
}
