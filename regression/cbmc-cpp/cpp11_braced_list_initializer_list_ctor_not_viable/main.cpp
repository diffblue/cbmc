#include <initializer_list>

struct name
{
  const char *s;
  name(const char *x) : s(x)
  {
  }
};

struct names
{
  int n;
  names() : n(0)
  {
  }
  names(std::initializer_list<name> l) : n(100 + (int)l.size())
  {
  }
  template <class It>
  names(It first, It last) : n((int)(last - first))
  {
  }
};

int take(const names &x)
{
  return x.n;
}

names make(int *p)
{
  return {p, p + 2};
}

int main()
{
  int a[3];
  names s;
  // the elements do not convert to `name': the initializer-list constructor
  // is not viable, and the constructor template takes them
  s = {a, a + 3};
  __CPROVER_assert(s.n == 3, "assignment");
  names t = {a, a + 1};
  __CPROVER_assert(t.n == 1, "copy-list-initialization");
  __CPROVER_assert(take({a, a + 3}) == 3, "argument");
  __CPROVER_assert(make(a).n == 2, "return");
  s = {"x", "y"};
  __CPROVER_assert(s.n == 102, "initializer-list constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
