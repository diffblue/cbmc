// N5008 [temp.variadic]/5: in `inv(p, fwd<Args>(args)...)', the pattern
// `fwd<Args>(args)' is instantiated once per element, the k-th naming the
// k-th elements of both packs.
template <class T>
struct remove_ref
{
  typedef T type;
};
template <class T>
struct remove_ref<T &>
{
  typedef T type;
};
template <class T>
T &&fwd(typename remove_ref<T>::type &t)
{
  return static_cast<T &&>(t);
}

template <class F, class O, class A>
auto inv(F f, O &&o, A &&a) -> decltype((fwd<O>(o).*f)(fwd<A>(a)))
{
  return (fwd<O>(o).*f)(fwd<A>(a));
}

struct B
{
  int b = 2;
  int g(int x)
  {
    return b + x;
  }
};

struct W
{
  int (B::*p)(int);
  template <class... Args>
  auto operator()(Args &&...args) const -> decltype(inv(p, fwd<Args>(args)...))
  {
    return inv(p, fwd<Args>(args)...);
  }
};

int main()
{
  B obj;
  int three = 3;
  W w{&B::g};
  __CPROVER_assert(w(obj, three) == 5, "lvalue arguments");
  __CPROVER_assert(w(obj, 4) == 6, "an rvalue argument");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
