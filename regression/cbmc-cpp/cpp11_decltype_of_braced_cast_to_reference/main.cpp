// decltype(R{}) with R = const int & is const int &.
template <typename A, typename B>
struct same
{
  static const bool value = false;
};

template <typename A>
struct same<A, A>
{
  static const bool value = true;
};

using R = const int &;

template <typename T>
bool check()
{
  return same<decltype(T{}), const int &>::value;
}

int main()
{
  __CPROVER_assert(
    same<decltype(R{}), const int &>::value, "alias: const int &");
  __CPROVER_assert(check<const int &>(), "template parameter: const int &");
  __CPROVER_assert(
    !same<decltype(R{}), const int>::value, "alias: not const int");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
