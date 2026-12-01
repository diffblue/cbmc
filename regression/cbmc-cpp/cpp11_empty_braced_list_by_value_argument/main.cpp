#include <initializer_list>

struct counter
{
  int v;
  counter() : v(7)
  {
  }
  explicit counter(int x) : v(x + 100)
  {
  }
  counter(std::initializer_list<int> l) : v(200 + (int)l.size())
  {
  }
  counter(const counter &o) : v(o.v)
  {
  }
  ~counter()
  {
  }
};

int take(counter c)
{
  return c.v;
}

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
  seq(std::initializer_list<T> l) : n((int)l.size())
  {
  }
  seq(const seq &o) : n(o.n)
  {
  }
  ~seq()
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

int size_of(seq<P> s)
{
  return s.n;
}

int main()
{
  // value-initialization by the default constructor, not counter(int{}) or
  // the initializer-list constructor ([over.match.list]/1)
  __CPROVER_assert(take({}) == 7, "default constructor");
  __CPROVER_assert(size_of({}) == 0, "no size constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
