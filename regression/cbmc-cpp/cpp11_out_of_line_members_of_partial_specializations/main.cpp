// Out-of-line definitions of the members of partial specializations define
// the members of those partial specializations, not of the primary template.
template <class T, class A>
struct vec
{
  int f();
  static int s;
  template <class U>
  int g(U);
  vec();
  int v;
  struct N
  {
    int h();
  };
};
template <class A>
struct vec<bool, A>
{
  int f();
  static int s;
  template <class U>
  int g(U);
  vec();
  int v;
  struct N
  {
    int h();
  };
};
template <class T, class A>
int vec<T, A>::f()
{
  return 1;
}
template <class T, class A>
int vec<T, A>::s = 10;
template <class T, class A>
template <class U>
int vec<T, A>::g(U)
{
  return 100;
}
template <class T, class A>
vec<T, A>::vec() : v(1000)
{
}
template <class T, class A>
int vec<T, A>::N::h()
{
  return 5;
}
// instantiated before the definitions of its members
struct user
{
  vec<bool, int> early;
};
template <class B>
int vec<bool, B>::f()
{
  return 2;
}
template <class B>
int vec<bool, B>::s = 20;
template <class B>
template <class V>
int vec<bool, B>::g(V)
{
  return 200;
}
template <class B>
vec<bool, B>::vec() : v(2000)
{
}
template <class B>
int vec<bool, B>::N::h()
{
  return 6;
}
template <int N, int M>
struct nt
{
  static int f();
};
template <int N>
struct nt<N, 0>
{
  static int f();
};
template <int N>
struct nt<0, N>
{
  static int f();
};
template <int N, int M>
int nt<N, M>::f()
{
  return 1;
}
template <int K>
int nt<K, 0>::f()
{
  return 2;
}
template <int K>
int nt<0, K>::f()
{
  return 3;
}
template <class F>
struct fn;
template <class R, class... As>
struct fn<R(As...)>
{
  int f();
};
template <class R, class... As>
int fn<R(As...)>::f()
{
  return sizeof...(As);
}
template <class T>
struct pt
{
  static int s;
  struct N
  {
    int h();
  };
};
template <class T>
struct pt<T *>
{
  static int s;
  struct N
  {
    int h();
  };
};
template <class T>
int pt<T>::s = 1;
template <class T>
int pt<T *>::s = 2;
template <class T>
int pt<T>::N::h()
{
  return 3;
}
template <class T>
int pt<T *>::N::h()
{
  return 4;
}
int main()
{
  vec<int, char> a;
  vec<bool, char> b;
  __CPROVER_assert(a.f() == 1 && b.f() == 2, "member function");
  __CPROVER_assert(
    vec<int, char>::s == 10 && vec<bool, char>::s == 20, "static data member");
  __CPROVER_assert(a.g(1) == 100 && b.g(1) == 200, "member template");
  __CPROVER_assert(a.v == 1000 && b.v == 2000, "constructor");
  vec<int, char>::N an;
  vec<bool, char>::N bn;
  __CPROVER_assert(an.h() == 5 && bn.h() == 6, "member of a nested class");
  user u;
  __CPROVER_assert(u.early.f() == 2, "instantiated before the definition");
  __CPROVER_assert(
    nt<1, 1>::f() == 1 && nt<1, 0>::f() == 2 && nt<0, 1>::f() == 3,
    "non-type arguments");
  fn<int(int, char)> x;
  __CPROVER_assert(x.f() == 2, "pack in the argument list");
  pt<int>::N pn;
  pt<int *>::N ppn;
  __CPROVER_assert(
    pt<int>::s == 1 && pt<int *>::s == 2 && pn.h() == 3 && ppn.h() == 4,
    "pointer pattern");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
