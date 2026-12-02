// Class template argument deduction through an alias template that fixes a
// non-type template argument (check natively with g++; clang++ implements it
// from version 19).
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
template <class T, int N>
struct Arr
{
  T v;
  Arr(T x) : v(x + N)
  {
  }
};
template <class T>
using Arr3 = Arr<T, 3>;
int main()
{
  Arr3 r(4L);
  __CPROVER_assert(
    is_same_t<decltype(r), Arr<long, 3>>::value && r.v == 7,
    "alias fixing a non-type argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
