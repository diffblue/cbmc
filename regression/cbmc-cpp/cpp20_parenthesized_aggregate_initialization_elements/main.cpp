// N5008 [dcl.init.general]/16.6.2.2: if no constructor is viable, an
// aggregate is initialized from a parenthesized expression-list; each
// element is copy-initialized from its expression ([dcl.init.aggr]/4.2),
// and more expressions than elements are ill-formed (/14).  An empty
// [[no_unique_address]] member is an element too.  [meta.unary.prop]/9:
// is_constructible<T, Args...> holds iff `T t(declval<Args>()...);' is
// well-formed.  /16.6.2: the copy constructor comes first, so `D d({{1},
// 2})' copies the temporary D{{1}, 2}.
#include <initializer_list>

struct N
{
};
struct P
{
  int a;
};
struct Q
{
  int a;
  int b;
};
struct B
{
  int b;
};
struct D : B
{
  int y;
};
struct E
{
};
struct W
{
  [[no_unique_address]] E e;
  int x;
};
struct V
{
  int first = 0;
  unsigned long count = 0;
  V() = default;
  explicit V(unsigned long n) : count(n)
  {
  }
  V(std::initializer_list<int> l) : first(*l.begin()), count(l.size())
  {
  }
};
struct M
{
  V v;
};

constexpr bool n_from_function_pointer = __is_constructible(N, void (*)());
constexpr bool p_from_function_pointer = __is_constructible(P, void (*)());
constexpr bool p_from_int = __is_constructible(P, int);
constexpr bool q_from_two_ints = __is_constructible(Q, int, int);
constexpr bool q_from_three_ints = __is_constructible(Q, int, int, int);
constexpr bool d_from_b_and_int = __is_constructible(D, B, int);
constexpr bool w_from_e_and_int = __is_constructible(W, E, int);
constexpr bool w_from_three = __is_constructible(W, E, int, int);

int main()
{
  __CPROVER_assert(!n_from_function_pointer, "N from void (*)()");
  __CPROVER_assert(!p_from_function_pointer, "P from void (*)()");
  __CPROVER_assert(p_from_int, "P from int");
  __CPROVER_assert(q_from_two_ints, "Q from two ints");
  __CPROVER_assert(!q_from_three_ints, "Q from three ints");
  __CPROVER_assert(d_from_b_and_int, "D from B and int");
  __CPROVER_assert(w_from_e_and_int, "W from E and int");
  __CPROVER_assert(!w_from_three, "W from E, int and int");

  long l = 5;
  Q q(l, 2.5);
  W w(E{}, 3);
  D d({{1}, 2});
  M m({7, 8});
#ifdef TOO_MANY
  Q bad(1, 2, 3);
#endif
  __CPROVER_assert(q.a == 5 && q.b == 2, "Q q(l, 2.5)");
  __CPROVER_assert(w.x == 3, "W w(E{}, 3)");
  __CPROVER_assert(d.b == 1 && d.y == 2, "D d({{1}, 2})");
  __CPROVER_assert(m.v.count == 2 && m.v.first == 7, "M m({7, 8})");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
