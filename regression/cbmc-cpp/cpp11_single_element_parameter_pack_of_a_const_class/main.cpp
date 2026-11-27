#include <optional>
#include <utility>

struct E
{
  int x;
  E(int a) : x(a)
  {
  }
};

template <class... A>
int count(A &&...)
{
  return sizeof...(A);
}

struct base
{
  E e;
  template <class... A>
  base(int, A &&...a) : e(static_cast<A &&>(a)...)
  {
  }
};

const E make()
{
  return E(3);
}

std::optional<E> wrap(const E &e)
{
  return std::move(e);
}

int main()
{
  const E c(4);
  __CPROVER_assert(count(std::move(c)) == 1, "deduced");
  __CPROVER_assert(count<const E>(std::move(c)) == 1, "explicit");
  base b(0, std::move(c));
  __CPROVER_assert(b.e.x == 4, "constructor");
  std::optional<E> o = make();
  std::optional<E> p = wrap(c);
  __CPROVER_assert(o->x == 3 && p->x == 4, "optional");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
