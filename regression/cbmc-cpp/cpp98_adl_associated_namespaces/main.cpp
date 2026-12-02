// The associated namespaces of argument-dependent lookup: the innermost
// enclosing non-inline namespace of a class and its inline namespaces.
namespace n
{
inline namespace v1
{
struct R
{
  int v = 1;
};
} // namespace v1
int f(const R &r)
{
  return r.v;
}
} // namespace n
namespace p
{
struct Q
{
  int v = 5;
};
inline namespace detail
{
int f(const Q &q)
{
  return q.v;
}
} // namespace detail
} // namespace p
struct G
{
  int v = 3;
};
int h(const G &g)
{
  return g.v;
}
namespace m
{
int f(int x)
{
  return x;
}
int h(int x)
{
  return x;
}
int test_r()
{
  n::R r;
  return f(r);
}
int test_q()
{
  p::Q q;
  return f(q);
}
int test_g()
{
  G g;
  return h(g);
}
} // namespace m
int main()
{
  __CPROVER_assert(m::test_r() == 1, "enclosing namespace of an inline one");
  __CPROVER_assert(m::test_q() == 5, "inline namespace of the namespace");
  __CPROVER_assert(m::test_g() == 3, "global namespace of a global class");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
