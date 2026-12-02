// Function templates constrained by trailing requires-clauses are ordered by
// subsumption.
template <class T>
concept Small = sizeof(T) <= 4;
template <class T>
concept Tiny = Small<T> && sizeof(T) <= 1;
template <class T>
int g(T)
  requires Small<T>
{
  return 1;
}
template <class T>
int g(T)
  requires Tiny<T>
{
  return 2;
}
template <class T>
  requires Small<T>
int k(T)
{
  return 1;
}
template <class T>
  requires Tiny<T>
int k(T)
{
  return 2;
}
template <Small T>
int m(T)
{
  return 1;
}
template <Tiny T>
int m(T)
{
  return 2;
}
int main()
{
  __CPROVER_assert(m('a') == 2, "type-constraint form");
  __CPROVER_assert(k('a') == 2, "requires-clause after the template head");
  __CPROVER_assert(g('a') == 2, "trailing requires-clause");
  __CPROVER_assert(g(0) == 1 && k(0) == 1 && m(0) == 1, "only Small");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
