int g, h, k;
int *p;
int write_g(void)
{
  g = 1;
  return 0;
}
int read_g(void)
{
  return g;
}
int write_h(void)
{
  h = 1;
  return 0;
}
int write_p(void)
{
  *p = 1;
  return 0;
}
int main(void)
{
  // write_h conflicts with no other call, the other two do
  int r = write_g() + read_g() + write_h();
  // p may point to g, so the write through p may conflict with read_g
  int c;
  p = c ? &g : &k;
  int s = read_g() + write_p();
  return r + s;
}
