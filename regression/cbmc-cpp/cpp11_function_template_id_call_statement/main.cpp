// `f<A>(x)(y);' calls the result of calling the function template f; it is
// no declaration of x, as f<A> is no type-name (the shape of Catch2's
// `std::forward<Fun>(fun)(std::forward<Args>(args)...);').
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

struct G
{
  int *p;
  void operator()(int x) const
  {
    *p = x + 1;
  }
};

template <class V>
void call(V &&v, int i)
{
  fwd<V>(v)(i);
}

namespace n
{
template <class T>
T &&fwd(typename remove_ref<T>::type &t)
{
  return static_cast<T &&>(t);
}
} // namespace n
template <class V>
void call_qualified(V &&v, int i)
{
  n::fwd<V>(v)(i);
}

// deducing the return type of invoke needs its body, which is this statement
template <class V>
struct impl
{
  static auto invoke(V &&v, int i)
  {
    fwd<V>(v)(i);
  }
};
template <class V>
auto via_member(V &&v, int i)
{
  return impl<V>::invoke(fwd<V>(v), i);
}

#ifdef NOT_A_DECLARATION
template <class V>
void declares(V &v, int i)
{
  fwd<V> w(i);
}
#endif

int main()
{
  int seen = 0;
  G g{&seen};
  call(g, 1);
  __CPROVER_assert(seen == 2, "statement");
  call_qualified(g, 4);
  __CPROVER_assert(seen == 5, "qualified");
  via_member(G{&seen}, 2);
  __CPROVER_assert(seen == 3, "deduced return type");
#ifdef NOT_A_DECLARATION
  declares(seen, 1);
#endif
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
