// For a dependent call, unqualified lookup sees the declarations visible at
// the template definition only.
int h(double)
{
  return 1;
}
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
  __CPROVER_assert(f(0) == 1, "dependent call: later h(int) not visible");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
