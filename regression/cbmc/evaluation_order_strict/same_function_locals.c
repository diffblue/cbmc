int f(int v)
{
  int local = v;
  local = local * 2;
  return local;
}
int main(void)
{
  // each call has its own parameters and locals
  int r = f(1) + f(2);
  __CPROVER_assert(r == 6, "r == 6");
  return 0;
}
