int x;
int f(void)
{
  x = 1;
  x = 0;
  return 0;
}
int g(void)
{
  return x;
}
int main(void)
{
  // not undefined: the bodies do not interleave; still reported, as f
  // writes what g reads
  int r = f() + g();
  __CPROVER_assert(r == 0, "r == 0");
  return 0;
}
