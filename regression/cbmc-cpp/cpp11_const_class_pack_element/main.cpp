// A template parameter pack whose one element is a const-qualified class type
// keeps the qualifier in the function template's body.
template <class T, class U>
struct same
{
  static const bool value = false;
};
template <class T>
struct same<T, T>
{
  static const bool value = true;
};

struct S
{
  typedef int type;
  static int f()
  {
    return 7;
  }
  int v;
};

template <class... A>
struct tl
{
};

template <class... A>
bool list_of()
{
  return same<tl<A...>, tl<const S>>::value;
}
template <class... A>
bool typedef_of()
{
  typedef tl<A...> L;
  return same<L, tl<const S>>::value;
}
template <class... A>
bool expanded_into()
{
  return same<A..., const S>::value;
}

template <class T>
T &&fwd(T &t)
{
  return static_cast<T &&>(t);
}
int sum()
{
  return 0;
}
template <class T, class... R>
int sum(T t, R... r)
{
  return t + sum(r...);
}
template <class... A>
int scope_uses()
{
  return sum(A::f()...) + sum(typename A::type(1)...);
}
template <class... A>
int forwards(A &&...a)
{
  return sum(fwd<A>(a).v...);
}

int main()
{
  const S cs{2};
  __CPROVER_assert(list_of<const S>(), "tl<A...>");
  __CPROVER_assert(typedef_of<const S>(), "typedef tl<A...>");
  __CPROVER_assert(expanded_into<const S>(), "same<A..., const S>");
  __CPROVER_assert(!list_of<S>(), "tl<S> is not tl<const S>");
  __CPROVER_assert(scope_uses<const S>() == 8, "A::f and A::type");
  __CPROVER_assert(forwards(static_cast<const S &&>(cs)) == 2, "forwarded");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
