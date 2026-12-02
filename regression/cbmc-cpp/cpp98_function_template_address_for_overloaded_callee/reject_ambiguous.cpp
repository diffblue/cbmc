// Each candidate takes a different function of the overload set: the call
// is ambiguous.
int mc(int a)
{
  return a;
}
long mc(long a)
{
  return a;
}
int h(int (*fp)(int))
{
  return 1;
}
int h(long (*fp)(long))
{
  return 2;
}
int main()
{
  return h(&mc);
}
