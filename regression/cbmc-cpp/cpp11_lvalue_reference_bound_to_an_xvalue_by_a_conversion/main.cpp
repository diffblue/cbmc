#include <functional>
#include <utility>

struct S
{
  int x;
};

struct wrapper
{
  S *p;
  operator S &() const
  {
    return *p;
  }
};

struct holder
{
  S &first;
  template <class U>
  holder(U &&u) : first(static_cast<U &&>(u))
  {
  }
};

std::pair<S &, bool> insert(S &s)
{
  return std::make_pair(std::ref(s), true);
}

int main()
{
  S s{1};
  holder h(wrapper{&s});
  h.first.x = 2;
  __CPROVER_assert(s.x == 2, "conversion of an xvalue");
  auto r = insert(s);
  r.first.x = 3;
  __CPROVER_assert(s.x == 3 && r.second, "pair of reference_wrapper");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
