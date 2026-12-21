// A user function whose body cannot be fully type-checked must not be kept
// incomplete with a warning, with the run reporting VERIFICATION SUCCESSFUL,
// exit 0 and no properties.  This program is ill-formed (the only
// conversion function's constraint is false for `unsigned long'; g++ rejects
// it), so it must be rejected: CONVERSION ERROR, exit 6, no SUCCESSFUL
// verdict.
extern "C" void __CPROVER_assert(bool, const char *);
#include <type_traits>
template <class T>
struct Wrap
{
  T v;
  template <class U, class = std::enable_if_t<std::is_same_v<U, char>>>
  operator U() const
  {
    return static_cast<U>(v);
  }
};
int main()
{
  Wrap<unsigned> w{5};
  unsigned long h = w;
  __CPROVER_assert(h == 5, "never reached");
  return 0;
}
