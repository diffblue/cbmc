#include <deque>
#include <stack>
#include <type_traits>

template <class T, class C = std::deque<T>>
struct wrapper
{
  C c;
  explicit wrapper(const C &s) : c(s)
  {
  }
  explicit wrapper(C &&s) : c(s)
  {
  }
  // as std::stack's allocator-extended constructor
  template <
    typename A,
    typename = typename std::enable_if<std::uses_allocator<C, A>::value>::type>
  explicit wrapper(const A &a) : c(a)
  {
  }
};

struct holder
{
  wrapper<bool> w;
  std::stack<bool> s;
  // the parameters of the implicit move constructors are copy-list-
  // initialized from {true}: the explicit constructor template is no
  // candidate, so only the constructors taking a deque are viable
  holder() : w({true}), s({false})
  {
  }
};

int main()
{
  holder h;
  __CPROVER_assert(h.w.c.size() == 1, "wrapper");
  __CPROVER_assert(h.s.size() == 1 && !h.s.top(), "stack");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
