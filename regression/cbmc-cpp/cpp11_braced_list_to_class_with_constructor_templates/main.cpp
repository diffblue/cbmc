// N5008 [over.ics.list]/7: a braced-init-list converts to a class with
// constructors if overload resolution per [over.match.list] chooses one,
// with the elements as the arguments ([over.match.list]/1.2).  S's
// constructor template takes two arguments, but none of S(const D &, const
// bool &) can be formed (bool has no member `alloc'), so `{true, false}'
// does not convert to S, and f(T &&) is the only viable function.
#include <initializer_list>
#include <stack>

struct D
{
  D(const D &) = default;
  D(D &&) = default;
};

struct S
{
  template <class A, class = typename A::alloc>
  S(const D &, const A &)
  {
  }
  int c;
};

struct T
{
  T(std::initializer_list<bool> l) : n(l.size())
  {
  }
  int n;
};

int f(T &&t)
{
  return t.n;
}

int f(S &&)
{
  return -1;
}

int main()
{
  __CPROVER_assert(f({true, false}) == 2, "f(T &&)");
  // the allocator-extended constructors of std::stack are such templates
  std::stack<bool> s({true, false});
  __CPROVER_assert(s.size() == 2, "stack(deque &&)");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
