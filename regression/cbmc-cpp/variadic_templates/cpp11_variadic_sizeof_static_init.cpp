// C++ [temp.variadic]/10 (sizeof...): `sizeof...(Pack)` is the number of
// elements in the pack.  Here sizeof...(T) is the initializer of a static
// data member of a class template, instantiated with a three-element and
// with an empty pack.

template <typename... T>
struct counter
{
  static const int n = sizeof...(T);
};

int main()
{
  __CPROVER_assert(
    counter<int, char, long>::n == 3, "sizeof...(T) in static init is 3");
  __CPROVER_assert(
    counter<>::n == 0, "sizeof...(T) in static init is 0 (empty)");
  return 0;
}
