#include <cstddef>
#include <span>
#include <type_traits>

struct P
{
  unsigned char d[8];
  int m[2][3];
};

template <class T, std::size_t N>
T *first(T (&a)[N])
{
  return a;
}

int main()
{
  const P p{{1, 2}, {{3}}};
  // [basic.type.qualifier]/3: the elements of a member array of a const
  // object are const
  static_assert(
    std::is_same<decltype((p.d)), const unsigned char(&)[8]>::value,
    "decltype((p.d))");
  static_assert(
    std::is_same<decltype(first(p.d)), const unsigned char *>::value,
    "T deduced as const unsigned char");
  static_assert(
    std::is_same<decltype(first(p.m)), const int(*)[3]>::value,
    "T deduced as const int[3]");
  __CPROVER_assert(*first(p.d) == 1, "first");
  auto s = std::span{p.d};
  static_assert(
    std::is_same<decltype(s)::element_type, const unsigned char>::value,
    "span<const unsigned char>");
  __CPROVER_assert(s.size() == 8 && s[1] == 2, "span");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
