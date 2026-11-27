#include <tuple>
#include <type_traits>
#include <utility>

struct swallow
{
  template <class T>
  const swallow &operator=(const T &) const
  {
    return *this;
  }
};

struct plain
{
  int x;
};

int main()
{
  // a const-qualified operator= may assign to a const object
  static_assert(
    std::is_assignable<const swallow &, const bool &>::value,
    "a const operator=");
  static_assert(
    !std::is_assignable<const plain &, const plain &>::value,
    "no const operator=");

  int i = 0;
  std::tie(i, std::ignore) = std::pair<int, bool>(1, true);
  __CPROVER_assert(i == 1, "tie(i, ignore) = pair");
  std::tie(std::ignore, i) = std::make_tuple(true, 2);
  __CPROVER_assert(i == 2, "tie(ignore, i) = tuple");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
