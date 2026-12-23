// Forwards an outer template's template-template parameter through an
// alias template to an inner template's template-template parameter, the
// pattern used by libstdc++'s `__detected_or_t<Default, Op, Args...>`:
//
//   template<typename _Default, template<typename...> class _Op,
//            typename... _Args>
//     using __detected_or_t
//       = typename __detected_or<_Default, _Op, _Args...>::type;
//
// The alias is instantiated with `_Op` bound to a class-scoped alias
// template, like libstdc++'s
// `__allocator_traits_base::__pointer<T> = typename T::pointer`. In the
// alias' definition the argument for the inner `_Op` is the outer
// template template parameter itself, which is a valid template-argument
// for a template template parameter ([temp.arg.template]/1).

template <
  typename _Default,
  template <typename...>
  class _Op,
  typename... _Args>
struct __detected_or
{
  using type = _Default;
};

template <
  typename _Default,
  template <typename...>
  class _Op,
  typename... _Args>
using __detected_or_t = typename __detected_or<_Default, _Op, _Args...>::type;

struct base
{
protected:
  template <typename _Tp>
  using __pointer = typename _Tp::pointer;
};

template <typename _Alloc>
struct alloc_traits : base
{
  using pointer = __detected_or_t<int *, __pointer, _Alloc>;
};

struct allocator_with_pointer
{
  using pointer = float *;
};

int main()
{
  using P = alloc_traits<allocator_with_pointer>::pointer;
  P p = nullptr;
  __CPROVER_assert(sizeof(p) >= 0, "TT-param alias forwarding works");
  return 0;
}
