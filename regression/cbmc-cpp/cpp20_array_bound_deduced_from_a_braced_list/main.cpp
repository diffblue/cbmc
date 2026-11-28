#include <array>
#include <string_view>

template <class T, unsigned long N>
unsigned long by_rvalue_reference(T (&&a)[N])
{
  return N + a[0];
}

template <class T, unsigned long N>
unsigned long by_const_reference(const T (&a)[N])
{
  return N;
}

int main()
{
  // [temp.deduct.call]/1: T from each element, N from the list's length
  __CPROVER_assert(by_rvalue_reference({1, 2, 3}) == 4, "T (&&)[N]");
  __CPROVER_assert(by_const_reference({1L, 2L}) == 2, "const T (&)[N]");
  auto a = std::to_array({1, 2, 3});
  auto b = std::to_array<std::string_view>({"ab", "c"});
  __CPROVER_assert(a.size() == 3 && a[2] == 3, "to_array");
  __CPROVER_assert(b.size() == 2 && b[0].size() == 2, "to_array<T>");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
