// A derived class can access a private destructor of its base class when
// the base class declares the derived class (template) as a friend
// ([class.friend]/2).  This pattern is used by libstdc++'s `std::pair`,
// which inherits from `std::__pair_base` and is declared as a
// template-friend of `__pair_base`.  Private members of `__pair_base` (its
// destructor in particular) are accessible to `pair`'s implicitly defined
// default constructor and destructor.  As in libstdc++, both classes are
// in a namespace, so the friend and base are namespace-qualified classes.

namespace ns
{

template <typename _T1, typename _T2>
struct pair;

template <typename U1, typename U2>
class __pair_base
{
  template <typename _T1, typename _T2>
  friend struct pair;
  __pair_base() = default;
  ~__pair_base() = default;
  __pair_base(const __pair_base &) = default;
  __pair_base &operator=(const __pair_base &) = delete;
};

template <typename _T1, typename _T2>
struct pair : public __pair_base<_T1, _T2>
{
  _T1 first;
  _T2 second;
};

} // namespace ns

int main()
{
  ns::pair<int, int> p;
  __CPROVER_assert(1, "pair-with-private-base-destructor elaborates");
  return 0;
}
