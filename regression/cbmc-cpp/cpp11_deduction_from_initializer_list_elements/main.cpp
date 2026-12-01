#include <initializer_list>
template <class T>
T first(std::initializer_list<T> l)
{
  return *l.begin();
}
template <class T>
T first(const T &a, const T &b)
{
  return a;
}
int main()
{
  long a = 3, b = 7, c = 5;
  __CPROVER_assert(first({a, b, c}) == 3, "list");
  __CPROVER_assert(first(a, b) == 3, "pair");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
