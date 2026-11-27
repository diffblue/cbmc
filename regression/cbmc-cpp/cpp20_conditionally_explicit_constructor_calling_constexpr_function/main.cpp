#include <type_traits>
#include <utility>
#include <vector>

template <class T>
struct box
{
  T t;
  box(T x) : t(x)
  {
  }
  template <class U>
  static constexpr bool convertible()
  {
    return std::is_convertible<U, T>::value;
  }
  template <class U>
  explicit(!convertible<U>()) box(box<U> &&u) : t(u.t)
  {
  }
};

struct only_explicit
{
  int i;
  explicit only_explicit(int _i) : i(_i)
  {
  }
};

long take(box<long> b)
{
  return b.t;
}

enum E
{
  A,
  B
};

int main()
{
  static_assert(
    std::is_convertible<box<int>, box<long>>::value, "explicit(false)");
  static_assert(
    !std::is_convertible<box<int>, box<only_explicit>>::value,
    "explicit(true)");
  __CPROVER_assert(take(box<int>(1)) == 1, "converting constructor");

  std::vector<std::pair<long, E>> v;
  v.push_back(std::make_pair(2, B));
  __CPROVER_assert(v.back().first == 2, "pair converting constructor");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
