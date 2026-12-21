// N5008 [temp.mem]/1 + [class.nest]/2: a member class template of a
// class template may be defined OUT OF LINE
// (`template<class V> template<bool B>
//  class take_view<V>::__sentinel { ... };`, the libc++ take_view
// sentinel shape).  The out-of-line definition completes the in-class
// declaration, so `__sentinel<true>{}' in end() creates an object of a
// complete class type.
extern "C" void __CPROVER_assert(bool, const char *);
template <class V>
struct take_view
{
  V base_;
  template <bool>
  class __sentinel;
  auto end()
  {
    return __sentinel<true>{};
  }
};
template <class V>
template <bool B>
class take_view<V>::__sentinel
{
};
int main()
{
  take_view<int> t{3};
  auto s = t.end();
  __CPROVER_assert(t.base_ == 3, "sentinel");
  return 0;
}
