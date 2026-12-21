// A constexpr conversion operator of a class template in a namespace
// (n::integral_constant<true>::operator bool) is usable in a constant
// expression: a value-initialized temporary of that class converts to
// bool at compile time and is used as a non-type template argument
// ([expr.const], [temp.arg.nontype]).

namespace n
{

template <bool _v>
struct integral_constant
{
  static constexpr bool value = _v;
  using value_type = bool;
  using type = integral_constant<_v>;
  constexpr operator value_type() const noexcept
  {
    return value;
  }
};

using true_type = integral_constant<true>;
using false_type = integral_constant<false>;

} // namespace n

template <bool B>
struct gate
{
  static constexpr bool value = B;
};

// The crucial line: convert a value-initialised namespaced
// template-class temporary to bool at compile time, used as a
// non-type template argument.  Constant evaluation needs the body of
// n::integral_constant<true>::operator bool.
using G = gate<n::true_type{}>;

int main()
{
  __CPROVER_assert(G::value, "namespaced constexpr operator bool resolved");
  return 0;
}
