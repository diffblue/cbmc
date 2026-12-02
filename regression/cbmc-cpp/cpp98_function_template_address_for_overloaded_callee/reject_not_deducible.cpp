// A template parameter is not deduced from an overload set.
int mc(int a)
{
  return a;
}
long mc(long a)
{
  return a;
}
template <class F>
int call(F f)
{
  return (int)f(3);
}
int main()
{
  return call(&mc);
}
