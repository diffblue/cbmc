struct Q
{
  int x;
  int y;
};
struct Q mk(void)
{
  struct Q q = {1, 2};
  return q;
}

unsigned get(void)
{
  return 0xffffffffu;
}
