// Members of a derived class hide the same-named members of its base, also
// in a specialization whose template arguments name an unnamed enumeration
// and in a class of an unnamed namespace.
template <unsigned long I, typename... T>
struct impl;
template <unsigned long I>
struct impl<I>
{
};
template <unsigned long I, typename H, typename... T>
struct impl<I, H, T...> : impl<I + 1, T...>
{
  typedef impl<I + 1, T...> inherited;
  H head;
  template <typename U, typename... V>
  impl(U u, V... v) : inherited(v...), head(u)
  {
  }
};
template <unsigned long I, typename H>
struct impl<I, H> : impl<I + 1>
{
  H head;
  template <typename U>
  impl(U u) : head(u)
  {
  }
};
// the shape of libstdc++'s std::tuple<T1, T2> and _Tuple_impl
template <typename... E>
struct tup;
template <typename A, typename B>
struct tup<A, B> : impl<0, A, B>
{
  typedef impl<0, A, B> inherited;
  template <typename U1, typename U2>
  tup(U1 a, U2 b) : inherited(a, b)
  {
  }
};
struct idt
{
  enum
  {
    VARIABLE,
    BINDING
  };
};

namespace
{
struct B
{
  typedef int T;
  int v = 1;
};
struct D : B
{
  typedef double T;
  int v = 2;
};
} // namespace

int main()
{
  tup<decltype(idt::BINDING), int> t(idt::BINDING, 2);
  __CPROVER_assert(t.head == idt::BINDING, "tup<unnamed enum, int>");
  D d;
  D::T x = 0.5;
  __CPROVER_assert(d.v == 2 && d.B::v == 1, "D::v hides B::v");
  __CPROVER_assert(x == 0.5, "D::T hides B::T");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
