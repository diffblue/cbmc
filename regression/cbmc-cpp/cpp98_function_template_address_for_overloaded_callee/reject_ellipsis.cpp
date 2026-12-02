// An overload set passed for an ellipsis has no target type.
int mc(int a)
{
  return a;
}
long mc(long a)
{
  return a;
}
int v(int n, ...)
{
  return n;
}
int main()
{
  return v(1, &mc);
}
