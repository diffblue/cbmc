static int target(int x)
{
  return x + 1;
}
int kernel_entry()
{
  return target(7);
}
