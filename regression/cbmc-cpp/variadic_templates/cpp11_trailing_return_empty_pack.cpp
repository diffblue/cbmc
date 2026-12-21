// N5008 [temp.variadic]/5,16: a pack expansion whose pack expands to ZERO
// elements produces an empty list.  A variadic forwarding helper whose
// trailing-return type is a `decltype` containing a function-call pack
// expansion --
//   auto invk(F f, Args... a) -> decltype(f(a...));
// -- deduced with an EMPTY pack (called with only the callable) must expand
// `f(a...)` to `f()` and resolve to the call's result type.
//
// For an empty deduced pack the pack parameter is never reached during
// deduction (the argument list is exhausted before the pack), so it must
// still count as an empty pack for the trailing-return `a...` to
// collapse to zero arguments and `decltype(invk(...))` to resolve.  This
// applies to both the plain `f(a...)` and the forwarding-cast
// `static_cast<Args&&>(a)...` forms (the non-empty cases of which are covered
// by cpp11_trailing_return_plain_pack and cpp11_trailing_return_fwd_pack).
//
// Header-free and non-vacuous (assertion 2 must FAIL).

extern "C" void __CPROVER_assert(int, const char *);

template <class T>
T &&declval();

template <class F, class... Args>
auto invk(F f, Args... a) -> decltype(f(a...));

struct C
{
  bool operator()() const;
};

int main()
{
  decltype(invk(declval<C>())) *p = 0;
  __CPROVER_assert(p == 0, "empty-pack decltype resolves");
  __CPROVER_assert(p != 0, "WRONG must FAIL");
  return 0;
}
