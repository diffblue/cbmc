// N5008 [expr.static.cast]/5: static_cast<T>(E) is valid if T is an
// aggregate whose first element E converts to; the result object is
// direct-initialized from E, which for an aggregate without a viable
// constructor initializes its elements ([dcl.init.general]/16.6.2.2).
// `T(E)' and `(T)E' are that cast ([expr.type.conv]/2, [expr.cast]/4);
// `T(E1, E2)' is the direct-initialization itself ([expr.type.conv]/2).
// The constructors are tried first; that they fail is no error.

struct P
{
  int x;
  int y;
};
struct Q
{
  int a;
};
union U
{
  int i;
  float f;
};
struct B
{
  int b;
};
struct D : B
{
  int y;
};
template <class T>
struct A
{
  T a;
  T b;
};

int main()
{
  Q q1 = Q(7);
  Q q2 = static_cast<Q>(4);
  Q q3 = (Q)5;
  P p1 = static_cast<P>(3);
  P p2 = P(1, 2);
  U u = U(9);
  D d = D(B{6});
  A<long> a = A<long>(8, 9);
#ifdef TOO_MANY
  P bad = P(1, 2, 3);
#endif
  __CPROVER_assert(q1.a == 7 && q2.a == 4 && q3.a == 5, "Q from int");
  __CPROVER_assert(p1.x == 3 && p1.y == 0, "P from int");
  __CPROVER_assert(p2.x == 1 && p2.y == 2, "P from two ints");
  __CPROVER_assert(u.i == 9, "U from int");
  __CPROVER_assert(d.b == 6 && d.y == 0, "D from B");
  __CPROVER_assert(a.a == 8 && a.b == 9, "A<long> from two ints");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
