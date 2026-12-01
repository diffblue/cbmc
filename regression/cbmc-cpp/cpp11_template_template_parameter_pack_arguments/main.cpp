template <typename T>
struct one
{
  static const int v = 1;
};
template <typename T>
struct two
{
  static const int v = 2;
};
template <template <typename> class... Cs>
struct sum_of
{
  static const int value = 0;
};
template <template <typename> class C, template <typename> class... Cs>
struct sum_of<C, Cs...>
{
  static const int value = C<int>::v + sum_of<Cs...>::value;
};
template <template <typename> class... Cs>
int total()
{
  return sum_of<Cs...>::value;
}
int main()
{
  __CPROVER_assert(sum_of<one, two, two>::value == 5, "recursive");
  __CPROVER_assert(total<two, one>() == 3, "function");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
