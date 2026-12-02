// The non-dependent call g(1) is bound at the definition of f, where no g is
// declared.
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
  __CPROVER_assert(f(0) == 2, "g is not visible in f");
  return 0;
}
