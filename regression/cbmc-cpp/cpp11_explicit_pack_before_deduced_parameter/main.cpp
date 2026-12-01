template <class... Ts>
struct box
{
};
template <class... Ts, class T>
int count(T &&)
{
  return sizeof...(Ts);
}
template <class... Ts, class T>
box<Ts...> &cast(T &&t)
{
  return static_cast<box<Ts...> &>(t);
}
struct derived : box<int, char>
{
};
int main()
{
  int x = 0;
  __CPROVER_assert(count<int, char>(x) == 2, "pack before deduced parameter");
  derived d;
  box<int, char> &b = cast<int, char>(d);
  __CPROVER_assert(&b == &d, "cast");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
