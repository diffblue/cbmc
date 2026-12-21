// C++11 partial ordering of class template partial specializations
// ([temp.spec.partial.order]): Pair<int *, int *> matches both Pair<T, T>
// and Pair<T *, T *>; the latter is more specialized and is selected.
// Pair<int, int> matches only Pair<T, T>.
template <typename T, typename U>
struct Pair
{
  static constexpr int id = 0;
};

template <typename T>
struct Pair<T, T>
{
  static constexpr int id = 1;
};

template <typename T>
struct Pair<T *, T *>
{
  static constexpr int id = 2;
};

int main()
{
  __CPROVER_assert(Pair<int, char>::id == 0, "primary template");
  __CPROVER_assert(Pair<int, int>::id == 1, "only <T, T> matches");
  __CPROVER_assert(Pair<int *, int *>::id == 2, "<T *, T *> is selected");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
