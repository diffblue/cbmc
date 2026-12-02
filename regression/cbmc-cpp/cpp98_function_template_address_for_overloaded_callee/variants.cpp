// Overload sets of non-template functions as arguments.
int mc(int a, int b)
{
  return a - b;
}
long mc(long a, long b)
{
  return a * b;
}
int g(int (*fp)(int, int))
{
  return fp(5, 1);
}
int sq(int x)
{
  return x * x;
}
double sq(double x)
{
  return x * x;
}
template <class T>
T apply(T (*f)(T), T x)
{
  return f(x);
}
int one(int x)
{
  return x + 1;
}
template <class F>
int call(F f)
{
  return f(3);
}
int main()
{
  __CPROVER_assert(g(&mc) == 4, "address of an overload set");
  __CPROVER_assert(g(mc) == 4, "overload set without &");
  __CPROVER_assert(apply(&sq, 2) == 4, "trial deduction");
  __CPROVER_assert(apply(sq, 3) == 9, "trial deduction without &");
  __CPROVER_assert(call(&one) == 4, "a single function deduces F");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
