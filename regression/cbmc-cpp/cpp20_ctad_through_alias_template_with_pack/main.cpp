// Class template argument deduction through an alias template whose template
// parameter is a pack (check natively with g++; clang++ implements it from
// version 19).
template <class A, class B>
struct is_same_t
{
  static constexpr bool value = false;
};
template <class A>
struct is_same_t<A, A>
{
  static constexpr bool value = true;
};
template <class T, class U>
struct P
{
  T a;
  U b;
  P(T x, U y) : a(x), b(y)
  {
  }
};
template <class... Ts>
using Q = P<Ts...>;
int main()
{
  Q q(1, 2.5);
  __CPROVER_assert(
    is_same_t<decltype(q), P<int, double>>::value && q.a == 1, "pack alias");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
