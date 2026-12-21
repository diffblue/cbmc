// N5008 [meta.unary.prop]: is_constructible<T, Args...> is true iff the variable
// definition `T t(declval<Args>()...);` is well-formed.  Here T = pair<const
// int, int> has a template move converting constructor `pair(pair<U1,U2>&&)`,
// and the argument `declval<pair<int,int>&&>()` is an rvalue of pair<int,int>,
// which binds to that constructor's `pair<U1,U2>&&` parameter (U1=U2=int).  So
// __is_constructible(pair<const int,int>, pair<int,int>&&) is TRUE (confirmed
// with g++ and clang++).
//
// The case exercised is the combination of an rvalue-reference converting
// constructor parameter and an rvalue-reference argument type; a
// const-lvalue-reference converting constructor or a by-value argument is a
// different case.
//
// This guards std::map/std::unordered_map insert for a convertible pair (the
// constrained `insert(_Pair&&)` overload's is_constructible<value_type,
// _Pair&&> guard), as used in src/util/expr.cpp, expr_util.cpp and
// irep_serialization.cpp.
//
// Header-free and non-vacuous (assertion 2 must FAIL).  Reduced from
// preprocessed <utility>/<type_traits>.

extern "C" void __CPROVER_assert(int, const char *);

template <class, class>
struct pair
{
  template <class U1, class U2>
  pair(pair<U1, U2> &&); // template move converting ctor
};

int main()
{
  __CPROVER_assert(
    __is_constructible(pair<const int, int>, pair<int, int> &&),
    "is_constructible via template move converting ctor");
  __CPROVER_assert(
    !__is_constructible(pair<const int, int>, pair<int, int> &&),
    "WRONG must FAIL");
  return 0;
}
