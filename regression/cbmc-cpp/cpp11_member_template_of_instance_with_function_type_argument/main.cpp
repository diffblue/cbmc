// Deducing the arguments of a member function template of a class template
// instance whose template arguments include a function type (as those of
// std::tuple<std::function<int()>, ...>'s base _Tuple_impl do).
namespace n
{
template <unsigned long, typename...>
struct impl;
template <unsigned long I, typename H, typename... T>
struct impl<I, H, T...>
{
  int assigned = 0;
  template <typename... U>
  void assign(impl<I, U...>)
  {
    assigned = I + sizeof...(U);
  }
};
template <typename... E>
struct tup : impl<1, E...>
{
  tup &operator=(tup in)
  {
    this->assign(in);
    return *this;
  }
};
template <typename>
struct fn
{
};
} // namespace n

int main()
{
  n::tup<n::fn<int()>, n::fn<int(int)>> a, b;
  a = b;
  __CPROVER_assert(a.assigned == 3, "assigned");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
