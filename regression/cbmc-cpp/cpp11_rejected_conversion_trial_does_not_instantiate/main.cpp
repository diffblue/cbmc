#include <initializer_list>

struct alloc
{
};

template <class T>
struct seq
{
  int n;
  seq() : n(0)
  {
  }
  // the body needs a default constructor of T, which P does not have: it
  // must not be instantiated, as nothing calls this constructor
  explicit seq(unsigned long k) : n((int)k)
  {
    T t;
    (void)t;
  }
  seq(unsigned long k, const T &) : n((int)k)
  {
  }
  template <class It>
  seq(It first, It last) : n((int)(last - first))
  {
  }
  seq(std::initializer_list<T> l) : n(100 + (int)l.size())
  {
  }
  seq(const seq &o) : n(o.n)
  {
  }
  // as std::vector's allocator-extended copy constructor: for `{n, p}' the
  // conversion of n to `const seq &' is tried, and seq(unsigned long) is
  // explicit
  seq(const seq &o, const alloc &) : n(o.n)
  {
  }
};

struct P
{
  explicit P(int x) : v(x)
  {
  }
  int v;
};

int main()
{
  unsigned long n = 2;
  // the elements do not convert to P: seq(unsigned long, const P &)
  seq<P> s{n, P{3}};
  __CPROVER_assert(s.n == 2, "two elements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
