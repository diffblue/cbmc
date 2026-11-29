// N5008 [dcl.meaning.general]/2, [basic.scope.scope]/2.9: a friend
// declaration binds no name, so qualified lookup does not find a function
// first declared as a friend in a class (a "hidden friend"), only
// argument-dependent lookup does ([basic.lookup.argdep]/4.2).  libc++'s
// ranges::iter_move is a customization point object in an inline
// namespace, next to the hidden friends `iter_move' of its iterators.
namespace lib
{
namespace detail
{
struct fn
{
  int operator()(int x) const
  {
    return x + 1;
  }
};
} // namespace detail
inline namespace cpo
{
constexpr detail::fn f{};
} // namespace cpo
struct S
{
  friend int f(S)
  {
    return 10;
  }
};
} // namespace lib

int main()
{
  auto g = lib::f;
  __CPROVER_assert(g(1) == 2, "the object");
  __CPROVER_assert(lib::f(2) == 3, "called");
  __CPROVER_assert(f(lib::S{}) == 10, "the friend, by ADL");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
