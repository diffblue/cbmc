#include <type_traits>

template <class T>
concept big = sizeof(T) > 1;

template <big T>
using only_big = T;

template <class T>
struct box
{
  T t;
  box(T x) : t(x)
  {
  }
};

// an unsatisfied constraint of the alias template removes the guide
template <class T>
box(T) -> box<only_big<T>>;

int main()
{
  box b{'c'};
  static_assert(std::is_same<decltype(b), box<char>>::value, "box<char>");
  __CPROVER_assert(b.t == 'c', "the constructor's guide");
  box l{2L};
  static_assert(std::is_same<decltype(l), box<long>>::value, "box<long>");
  __CPROVER_assert(l.t == 2, "the explicit guide");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
