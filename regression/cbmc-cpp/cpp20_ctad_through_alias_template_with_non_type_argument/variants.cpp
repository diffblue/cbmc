// Class template argument deduction through alias templates that fix some
// of the class template's arguments (check natively with g++; clang++
// implements it from version 19).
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
template <class T>
using PI = P<int, T>;
template <class... Ts>
using QI = P<int, Ts...>;
template <class T, int N>
struct Arr
{
  T v;
  Arr(T x) : v(x + N)
  {
  }
};
template <class T>
using Arr2 = Arr<T, 2>;
int main()
{
  PI p(1.5, 2.5);
  __CPROVER_assert(
    is_same_t<decltype(p), P<int, double>>::value && p.a == 1,
    "alias fixing a type argument");
  QI q(1, 'c');
  __CPROVER_assert(
    is_same_t<decltype(q), P<int, char>>::value && q.b == 'c',
    "pack alias after a fixed argument");
  Arr2 r(1);
  Arr2 s = r;
  __CPROVER_assert(
    is_same_t<decltype(s), Arr<int, 2>>::value && s.v == 3,
    "copy deduction candidate");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
