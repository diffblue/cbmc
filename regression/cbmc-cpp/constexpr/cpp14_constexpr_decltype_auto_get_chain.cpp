// N5008 [dcl.spec.auto] + [temp.point]/1 + [temp.inst]/5: a `constexpr`
// function template with a *deduced* return type (`decltype(auto)`) that
// forwards to another `constexpr` function template with a derived-to-base
// pack parameter -- the libstdc++ `std::get` -> `std::__get_helper` ->
// `_Tuple_impl::_M_head` shape.
//
// `get<0>(t)` (deduced return type) forwards to `helper<0>(t)`, which takes
// `TI<_I, _H, _T...>&` and is reached by a [temp.deduct.call]/4.3
// derived-to-base conversion from `Tup<int>` (base `TI<0, int>`, `_T` empty).
//
// Both calls are ordinary run-time calls.  The return type of `get` is
// deduced from its return statement, `helper<_I>(t)', whose declared return
// type is `_H&' ([dcl.spec.auto]: decltype(auto) keeps the reference), and
// the call of `helper' in that return statement must bind `_H' and `_T...'
// through the derived-to-base conversion.  So `get<0>(t)' is an lvalue
// referring to the stored int.
//
// Assertion 1 SUCCEEDs; assertion 2 (a wrong value) FAILs, proving non-vacuity.

template <unsigned long, typename _H>
struct HB
{
  _H v;
  static _H &mh(HB &b)
  {
    return b.v;
  }
};

template <unsigned long, typename...>
struct TI
{
};

template <unsigned long _I, typename _H, typename... _T>
struct TI<_I, _H, _T...> : TI<_I + 1, _T...>, HB<_I, _H>
{
  typedef HB<_I, _H> _B;
  static _H &mh(TI &t)
  {
    return _B::mh(t);
  }
};

template <typename... _E>
struct Tup : TI<0, _E...>
{
};

template <unsigned long _I, typename _H, typename... _T>
constexpr _H &helper(TI<_I, _H, _T...> &t)
{
  return TI<_I, _H, _T...>::mh(t);
}

template <unsigned long _I, typename... _E>
constexpr decltype(auto) get(Tup<_E...> &t)
{
  return helper<_I>(t);
}

int main()
{
  Tup<int> t;
  get<0>(t) = 42;
  int a = get<0>(t);
  __CPROVER_assert(a == 42, "constexpr decltype(auto) get chain");
  __CPROVER_assert(a == 999, "WRONG (must FAIL)");
  return 0;
}
