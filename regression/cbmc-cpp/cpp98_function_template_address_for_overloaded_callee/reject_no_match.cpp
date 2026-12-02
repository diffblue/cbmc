// No function of the overload set has the type of the parameter.
long mc(long a, long b)
{
  return a * b;
}
char mc(char a)
{
  return a;
}
int g(int (*fp)(int, int))
{
  return fp(5, 1);
}
int main()
{
  return g(&mc);
}
