#include <array>
#include <cstddef>
#include <span>
#include <tuple>
#include <type_traits>
#include <vector>

template <class T, std::size_t N = 0>
struct S
{
  template <class R>
  S(R &&)
  {
  }
};
template <class T, std::size_t M>
S(T (&)[M]) -> S<T, M>;
template <class R>
S(R &&) -> S<R, 1>;

int main()
{
  // [over.match.class.deduct]/1: the guides are candidates of an overload
  // resolution, which prefers the more specialized T (&)[M] for an array
  unsigned char a[4] = {1, 2, 3, 4};
  auto s = S{a};
  static_assert(std::is_same_v<decltype(s), S<unsigned char, 4>>, "S{a}");
  int i = 0;
  auto r = S{i};
  static_assert(std::is_same_v<decltype(r), S<int &, 1>>, "S{i}");

  const unsigned char ca[4] = {};
  std::array<int, 3> sa{1, 2, 3};
  const std::array<int, 3> csa{4, 5, 6};
  std::vector<int> v{7, 8};
  auto s1 = std::span{a};
  auto s2 = std::span{ca};
  auto s3 = std::span{sa};
  auto s4 = std::span{csa};
  auto s5 = std::span{v};
  static_assert(std::is_same_v<decltype(s1), std::span<unsigned char, 4>>);
  static_assert(
    std::is_same_v<decltype(s2), std::span<const unsigned char, 4>>);
  static_assert(std::is_same_v<decltype(s3), std::span<int, 3>>);
  static_assert(std::is_same_v<decltype(s4), std::span<const int, 3>>);
  static_assert(std::is_same_v<decltype(s5), std::span<int>>);
  __CPROVER_assert(s1[3] == 4 && s4[0] == 4 && s5[1] == 8, "spans");

  // a trailing function parameter pack in a guide
  std::array b{1, 2, 3};
  static_assert(std::is_same_v<decltype(b), std::array<int, 3>>);
  std::tuple t{1, 'c', 2.0};
  static_assert(std::is_same_v<decltype(t), std::tuple<int, char, double>>);
  __CPROVER_assert(b[2] == 3 && std::get<1>(t) == 'c', "array and tuple");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
