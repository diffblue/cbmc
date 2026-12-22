int *volatile vp;
int x;
int h(int v)
{
  return v;
}
int main(void)
{
  vp = &x;
  // reads x through the volatile pointer vp; nothing writes x
  return h(*vp) + x;
}
