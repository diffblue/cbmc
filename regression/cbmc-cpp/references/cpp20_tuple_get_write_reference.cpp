// N5008 [temp.deduct.call]/4.3, [class.member.lookup], [over.match.funcs]: a
// header-free model, reduced from libstdc++, of the std::get<0> write path
// (std::get -> std::__get_helper -> _Tuple_impl::_M_head, where _M_head is a
// static member inherited from a _Head_base base).  Well-defined under a
// conforming compiler: get<0>(t)=42 then reading get<0>(t) yields 42 (verified
// with g++).
//
// get<0> is constexpr; its body instantiates __get_helper<0>, whose body
// resolves the inherited static call _Tuple_impl<0,int>::_M_head(__t) via a
// derived-to-base conversion of the by-value argument.  The sibling SFINAE
// overload
// `__enable_if_t<__i >= sizeof...(_Types)> __get_helper(tuple<_Types...>)`
// fails deduction, which must not affect that resolution.
//
// Assertion 1 (the write took effect) must SUCCEED and assertion 2 (a wrong
// value) must FAIL, proving non-vacuity.
template <bool, typename>
struct enable_if;
template <typename _Tp>
struct enable_if<true, _Tp>
{
  typedef _Tp type;
};
template <bool _Cond, typename _Tp = void>
using __enable_if_t = enable_if<_Cond, _Tp>::type;
template <unsigned long, typename>
struct tuple_element;
template <long __i, typename _Tp>
using __tuple_element_t = tuple_element<__i, _Tp>::type;
template <typename... _Types>
void __find_uniq_type_in_pack();
template <long, typename...>
struct _Nth_type;
template <typename _Tp0, typename... _Rest>
struct _Nth_type<0, _Tp0, _Rest...>
{
  using type = _Tp0;
};
int _M_head_impl;
struct _Head_base
{
  static int &_M_head(_Head_base)
  {
    return _M_head_impl;
  }
};
template <unsigned long, typename...>
struct _Tuple_impl;
template <unsigned long _Idx, typename _Head>
struct _Tuple_impl<_Idx, _Head> : _Head_base
{
};
template <typename... _Elements>
struct tuple : _Tuple_impl<0, _Elements...>
{
};
template <unsigned long __i, typename... _Types>
struct tuple_element<__i, tuple<_Types...>>
{
  using type = _Nth_type<__i, _Types...>::type;
};
template <int __i, typename... _Tail>
int &__get_helper(_Tuple_impl<__i, int, _Tail...> __t)
{
  return _Tuple_impl<__i, int>::_M_head(__t);
}
template <int __i, typename... _Types>
__enable_if_t<__i >= sizeof...(_Types)> __get_helper(tuple<_Types...>);
template <int __i, typename... _Elements>
constexpr __tuple_element_t<__i, tuple<_Elements...>> &
get(tuple<_Elements...> __t)
{
  return __get_helper<__i>(__t);
}
int main()
{
  tuple<int> t;
  get<0>(t) = 42;
  int a = get<0>(t);
  __CPROVER_assert(a == 42, "tuple get write/read");
  __CPROVER_assert(a == 999, "WRONG (must FAIL)");
}
