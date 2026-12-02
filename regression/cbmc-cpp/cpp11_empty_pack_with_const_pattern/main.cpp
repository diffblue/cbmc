// A function parameter pack `const Ts &...' or `const Ts...' may be empty.
template <class... Ts>
int count(const Ts &...rest)
{
  return (int)sizeof...(rest);
}
template <class... Ts>
int count_v(const Ts... rest)
{
  return (int)sizeof...(rest);
}
struct H
{
  template <class T, class... Ts>
  int combine(const T &arg, const Ts &...args)
  {
    return (int)arg + combine(args...);
  }
  int combine()
  {
    return 0;
  }
};
int main()
{
  __CPROVER_assert(count() == 0, "count() with const Ts &...");
  __CPROVER_assert(count_v() == 0, "count_v() with const Ts...");
  H h;
  __CPROVER_assert(h.combine(1u, 2u) == 3, "recursive member template");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
