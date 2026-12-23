// C++17: copy-initializing a std::optional<T> from a T value
// (the canonical `return v;` into an `optional<T>` return type).
//
// This exercises std::optional's converting constructor
//   template<typename _Up = _Tp, _Requires<...> = true>
//   optional(_Up&& __t);
// whose SFINAE constraint `_Requires<...>` references the CLASS
// template parameter `_Tp` (e.g., `is_constructible<_Tp, _Up>`).
//
// Deducing a member constructor template of an instantiated class
// template needs the class's own template arguments in scope: `_Tp` in
// the constraint is bound to the class's argument (`int` for
// std::optional<int>), so the converting constructor is viable and
// `return x;` converts the int ([class.temp.mem], [temp.deduct.call]).
// This matters for any namespaced class template, i.e. everything in `std`.
//
// Verified at the goto-program level: a correctly-elaborated
// std::optional<int> exceeds symbolic-execution memory limits, but
// the goto program must show the converting constructor being
// invoked with the int rvalue (so the conversion succeeds).

#include <optional>

std::optional<int> make_opt(int x)
{
  return x;
}

int main()
{
  return make_opt(7).has_value() ? 0 : 1;
}
