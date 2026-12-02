// A non-dependent name in a template binds at the template definition.
int g(double)
{
  return 1;
}
template <class T>
int f(T)
{
  return g(1);
}
int g(int)
{
  return 2;
}
int main()
{
  __CPROVER_assert(f(0) == 1, "non-dependent call bound at definition");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
