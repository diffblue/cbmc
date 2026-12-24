// N5008 [temp.variadic]/9, [temp.deduct.call]: a layer of libstdc++'s
// `std::function<R(A...)>` converting-constructor constraint.
// `__invoke_result` is defined in terms of the variadic helper
// `std::__invoke`:
//
//   __invoke_result<F, A...>::type
//     = decltype(std::__invoke(declval<F>(), declval<A>()...));
//
// so after the call-argument pack `declval<A>()...` is expanded (see
// cpp11_decltype_pack_nested_trait_ctor), the resulting call is to a VARIADIC
// FUNCTION TEMPLATE (`invoke_fn` below) whose own parameter pack must be
// deduced from the two expanded arguments, and whose trailing return type
// `decltype(f(args...))` must then be expanded -- all inside an unevaluated
// operand during the constructor's SFINAE.  The type pack nested inside the
// helper's forwarding-reference parameters (`Args&&`) must be recognized in
// that trailing return type.  If the constraint fails to elaborate, overload
// resolution reports "found no match" and the construction passes vacuously
// (unsound).
//
// Constructing a multi-argument std::function depends on this (e.g. CBMC's
// own make_bvrep).
//
// Header-free and non-vacuous (assertion 2 must FAIL).

extern "C" void __CPROVER_assert(int, const char *);

template <class T>
T &&declval();

template <class F, class... Args>
auto invoke_fn(F &&f, Args &&...a)
  -> decltype(static_cast<F &&>(f)(static_cast<Args &&>(a)...));

template <class F, class... A>
struct invoke_result
{
  using type = decltype(invoke_fn(declval<F>(), declval<A>()...));
};

template <class>
struct Fn;

template <class R, class... A>
struct Fn<R(A...)>
{
  int tag;
  template <class F, class = typename invoke_result<F &, A...>::type>
  Fn(F) : tag(7)
  {
  }
};

int main()
{
  Fn<bool(bool, bool)> g = [](bool p, bool q) { return p && q; };
  __CPROVER_assert(g.tag == 7, "variadic-invoke two-arg-pack constructor");
  __CPROVER_assert(g.tag == 0, "WRONG must FAIL");
  return 0;
}
