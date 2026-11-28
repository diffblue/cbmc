#include <functional>
#include <map>

namespace lib
{
template <class>
struct fn;
template <class R, class... A>
struct fn<R(A...)>
{
  R (*f)(A...);
};
} // namespace lib

template <class T>
struct node
{
  T v;
};

struct two
{
  void *a, *b;
  two(void *x, void *y) : a(x), b(y)
  {
  }
};

struct probe
{
  bool run(node<lib::fn<int()>> *x)
  {
    // R(x, x) converts to the typedef R; the template parameter R of
    // lib::fn<R(A...)>, a template argument of x's type, is no candidate
    typedef two R;
    R r = R(x, x);
    return r.a == x;
  }
};

int main()
{
  node<lib::fn<int()>> n;
  probe p;
  __CPROVER_assert(p.run(&n), "explicit type conversion");

  std::map<int, std::function<int()>> m;
  m[1] = []() { return 2; };
  m.insert({3, []() { return 4; }});
  __CPROVER_assert(m.size() == 2 && m[1]() == 2, "map of std::function");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
