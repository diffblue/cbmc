// For the dependent call h(t), ordinary lookup at the definition of f finds
// no h, and argument-dependent lookup adds none for int.
template <class T>
int f(T t)
{
  return h(t);
}
int h(int)
{
  return 2;
}
int main()
{
  __CPROVER_assert(f(0) == 2, "h is not visible in f");
  return 0;
}
