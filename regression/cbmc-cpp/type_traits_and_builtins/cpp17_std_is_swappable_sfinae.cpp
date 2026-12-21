// libstdc++'s `std::is_swappable<T>` (and transitively, `std::array<T, N>`)
// performs overload resolution for swap, with SFINAE substitution into the
// return type of each swap candidate.
//
// Relevant declaration: libstdc++ 13's <type_traits> line 2721:
//   template<typename _Tp>
//     _Require<__not_<__is_tuple_like<_Tp>>,
//              is_move_constructible<_Tp>,
//              is_move_assignable<_Tp>>
//     swap(_Tp&, _Tp&) noexcept(...);
//
// Substituting `_Tp = double` into the return type
//   _Require<__not_<__is_tuple_like<double>>, ...>
// (which unfolds to
//   __enable_if_t<__and_<__not_<__is_tuple_like<double>>, ...>::value>
// via the alias at type_traits line 2224, with `__not_<_Pp>` defined as
//   : __bool_constant<!bool(_Pp::value)>
// at type_traits line 181) evaluates `_Pp::value` where `_Pp` is a
// class-template specialisation.
//
// Per [temp.deduct.general]/8 ("any other invalid type or expression ... is
// a deduction failure"), a substitution failure inside the return
// type of a function-template candidate is absorbed silently
// during overload resolution: no error is emitted, and the candidate is
// simply removed.
//
// `std::is_swappable<double>::value` is well-formed and
// evaluates to true (double is trivially swappable).

#include <type_traits>

int main()
{
  static_assert(std::is_swappable<double>::value, "double is swappable");
  return 0;
}
