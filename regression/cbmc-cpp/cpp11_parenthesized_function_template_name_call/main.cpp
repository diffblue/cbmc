#include <initializer_list>
extern "C" void __CPROVER_assert(bool, const char *);

template <class T>
const T &larger(const T &a, const T &b)
{
  return a < b ? b : a;
}

// not viable for two arguments; its body is ill-formed for a T without <
template <class T>
T larger(std::initializer_list<T> l)
{
  const T *best = l.begin();
  for(const T *p = l.begin(); p != l.end(); ++p)
    if(*best < *p)
      best = p;
  return *best;
}

struct S
{
  int x;
};

int sum(std::initializer_list<S> l)
{
  int s = 0;
  for(const S &e : l)
    s += e.x;
  return s;
}

int main()
{
  int a = 3, b = 4;
  // a parenthesized name followed by a parenthesized list, like a cast
  int m = (larger)(a, b);
  __CPROVER_assert(m == 4, "larger");
  __CPROVER_assert(sum({S{1}, S{2}}) == 3, "sum");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
