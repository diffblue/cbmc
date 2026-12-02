// A function parameter pack `const Ts &...' or `const Ts...' may be empty.
template <class... Ts>
int count(const Ts &...rest)
{
  return (int)sizeof...(rest);
}
template <class T, class... Ts>
int first(const T &a, const Ts &...)
{
  return (int)a;
}
template <class... Ts>
int count_v(const Ts... rest)
{
  return (int)sizeof...(rest);
}
struct H
{
  template <class T, class... Ts>
  int combine(int l, const T &arg, const Ts &...args)
  {
    return (int)arg + combine(l, args...);
  }
  int combine(int)
  {
    return 0;
  }
};
int main()
{
  __CPROVER_assert(count() == 0, "count() with const Ts &...");
  __CPROVER_assert(first(2) == 2, "first(2) with an empty const Ts &...");
  __CPROVER_assert(count_v() == 0, "count_v() with const Ts...");
  H h;
  __CPROVER_assert(h.combine(0, 1u, 2u, 3u) == 6, "recursive member template");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
