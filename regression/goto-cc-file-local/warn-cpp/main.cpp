extern int target(int);
int kernel_entry();
int harness()
{
  return target(0);
}
int main()
{
  int (*fp)(int) = target;
  return harness() + fp(1) + kernel_entry();
}
