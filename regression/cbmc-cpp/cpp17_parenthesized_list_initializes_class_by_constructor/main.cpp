// C++17 [dcl.init]/17.6.2: direct-initialization of a class from a
// parenthesized expression-list considers its constructors only;
// aggregate initialization from a parenthesized list is new in C++20
// (N5008 [dcl.init.general]/16.6.2.2).  [meta.unary.prop]/9:
// is_constructible<T, Args...> holds iff `T t(declval<Args>()...);' is
// well-formed.  A single braced list initializes the copy constructor's
// parameter: `D d({{1}, 2})' copies the temporary D{{1}, 2}.

struct P
{
  int x;
  int y;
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

constexpr bool p_from_two_ints = __is_constructible(P, int, int);
constexpr bool d_from_b_and_int = __is_constructible(D, B, int);
constexpr bool d_from_b = __is_constructible(D, B);
constexpr bool d_from_int = __is_constructible(D, int);
constexpr bool d_from_x = __is_constructible(D, X);

int main()
{
  __CPROVER_assert(!p_from_two_ints, "P from two ints");
  __CPROVER_assert(!d_from_b_and_int, "D from B and int");
  __CPROVER_assert(!d_from_b, "D from B");
  __CPROVER_assert(!d_from_int, "D from int");
  __CPROVER_assert(d_from_x, "D from X");

  D d({{1}, 2});
  P p({3, 4});
  X x;
  D e(x);
  P *q = new P{9, 10};
  P r = P{11, 12};
#ifdef PARENTHESES
  P bad(1, 2);
#endif
  __CPROVER_assert(d.b == 1 && d.y == 2, "D d({{1}, 2})");
  __CPROVER_assert(p.x == 3 && p.y == 4, "P p({3, 4})");
  __CPROVER_assert(e.b == 7 && e.y == 8, "D e(x)");
  __CPROVER_assert(q->y == 10 && r.x == 11, "P{9, 10} and P{11, 12}");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
