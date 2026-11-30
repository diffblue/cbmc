// C++17 [dcl.init]/17.6.2: direct-initialization of a class from a
// parenthesized expression-list considers its constructors only; N5008
// [dcl.init.general]/16.6.2.2 adds aggregate initialization in C++20.  A
// new-initializer ([expr.new]/24.2), a mem-initializer ([class.base.init]/7)
// and static_cast<T>(e) ([expr.static.cast]/5) direct-initialize.  An
// aggregate has no constructor taking two arguments, or an int.  The
// braced forms, copies, conversion functions and `r({3, 4})' are valid
// in C++17 (`e({{5}, 6})' copies the temporary D{{5}, 6}); ALL selects the
// forms that are valid since C++20 only.
#include <new>

struct P
{
  int x;
  int y;
};
struct Q
{
  int a;
};
struct B
{
  int b;
};
struct D : B
{
  int y;
};
struct X
{
  operator D() const
  {
    D d{};
    d.b = 7;
    d.y = 8;
    return d;
  }
};

struct M
{
  P p;
  P r;
  Q q;
  D d;
  D e;
  M(const Q &o) : p{1, 2}, r({3, 4}), q(o), d(X{}), e({{5}, 6})
  {
  }
};
struct N : P
{
  N() : P{3, 4}
  {
  }
  N(const P &o) : P(o)
  {
  }
};
struct L
{
  P p{5, 6};
  Q q = {7};
  L()
  {
  }
};

#if defined(NEW) || defined(ALL)
P *new_p()
{
  return new P(3, 4);
}
#endif
#if defined(MEMBER) || defined(ALL)
struct MP
{
  P p;
  MP() : p(1, 2)
  {
  }
};
#endif
#if defined(MEMBER_ONE) || defined(ALL)
struct MQ
{
  Q q;
  MQ() : q(1)
  {
  }
};
#endif
#if defined(BASE) || defined(ALL)
struct BP : P
{
  BP() : P(1, 2)
  {
  }
};
#endif
#if defined(CAST) || defined(ALL)
D cast_d()
{
  return static_cast<D>(B{1});
}
#endif
#if defined(TEMPLATE) || defined(ALL)
template <class T>
T *make()
{
  return new T(5, 6);
}
int made()
{
  return make<P>()->x;
}
#endif

int main()
{
  P *a = new P{1, 2};
  P *b = new P({3, 4});
  alignas(P) char buffer[sizeof(P)];
  P *c = ::new(buffer) P(P{5, 6});
  M m(Q{9});
  N n;
  N n2(P{5, 6});
  L l;
  __CPROVER_assert(a->y == 2 && b->x == 3 && c->y == 6, "new");
  __CPROVER_assert(
    m.p.y == 2 && m.r.x == 3 && m.q.a == 9 && m.d.y == 8 && m.e.b == 5 &&
      m.e.y == 6,
    "mem-initializers");
  __CPROVER_assert(n.x == 3 && n2.y == 6, "base mem-initializers");
  __CPROVER_assert(l.p.y == 6 && l.q.a == 7, "default member initializers");
#ifdef ALL
  __CPROVER_assert(
    new_p()->y == 4 && MP().p.y == 2 && MQ().q.a == 1 && BP().y == 2 &&
      cast_d().b == 1 && made() == 5,
    "C++20 forms");
#endif
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
