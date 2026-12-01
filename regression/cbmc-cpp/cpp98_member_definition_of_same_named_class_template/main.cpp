// The out-of-line definitions of the members of two class templates of the
// same name, nested in different classes or namespaces, belong to their own
// class template.  B::st<D> and b::st<D> are instantiated before their
// members are defined.
struct A
{
  template <class T>
  struct st
  {
    static int f();
  };
};
template <class T>
int A::st<T>::f()
{
  return 1;
}

struct B
{
  template <class T>
  struct st
  {
    static int f();
  };
};
struct D : B::st<D>
{
  int g()
  {
    return f();
  }
};
template <class T>
int B::st<T>::f()
{
  return 2;
}

namespace a
{
template <class T>
struct st
{
  static int f();
};
template <class T>
int st<T>::f()
{
  return 3;
}
} // namespace a

namespace b
{
template <class T>
struct st
{
  static int f();
};
struct D : st<D>
{
  int g()
  {
    return f();
  }
};
template <class T>
int st<T>::f()
{
  return 4;
}
} // namespace b

int main()
{
  D d;
  b::D bd;
  __CPROVER_assert(d.g() == 2, "B::st's member");
  __CPROVER_assert(bd.g() == 4, "b::st's member");
  __CPROVER_assert(A::st<int>::f() == 1, "A::st's member");
  __CPROVER_assert(a::st<int>::f() == 3, "a::st's member");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
