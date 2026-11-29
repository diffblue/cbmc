// N5008 [over.match.class.deduct]/2, [over.match.list]/1.1: for a
// braced-init-list, the guides from initializer-list constructors are
// tried first; the other guides only if none of those is viable.
#include <initializer_list>

template <class T>
struct vec
{
  vec(std::initializer_list<T> l) : n(l.size())
  {
  }
  template <class It>
  vec(It, It) : n(100)
  {
  }
  int n;
};

template <class It>
vec(It, It) -> vec<long>;

template <class X, class Y>
struct same
{
  static const bool value = false;
};
template <class X>
struct same<X, X>
{
  static const bool value = true;
};

int main()
{
  vec v{1, 2};
  static_assert(same<decltype(v), vec<int>>::value, "the list");
  __CPROVER_assert(v.n == 2, "two elements");
  vec w(1, 2);
  static_assert(same<decltype(w), vec<long>>::value, "the guide");
  __CPROVER_assert(w.n == 100, "the iterator constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
