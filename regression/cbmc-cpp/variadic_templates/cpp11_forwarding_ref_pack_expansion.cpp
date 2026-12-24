// N5008 [temp.variadic]/9, [dcl.ref] (reference collapsing): expanding a
// FORWARDING-REFERENCE parameter pack `A&&... a` in a function-call argument
// pattern `f(static_cast<A&&>(a)...)` (i.e. `f(std::forward<A>(a)...)`) must
// produce, for each element k, the argument `static_cast<A_k&&>(a$k)` with the
// k-th deduced type substituted in lockstep with the k-th expanded value
// parameter.  This is the body of libstdc++'s variadic `std::__invoke`.
//
// The type pack `A` must be substituted in lockstep with the value pack `a`
// also in a pattern argument that merely *contains* the pack
// (`f(static_cast<A&&>(a)...)`), not only in a bare value-pack argument
// (`f(a...)`); otherwise the forwarded arguments carry the wrong type/value
// and the call computes the wrong result.
//
// Multi-argument std::function construction needs this, together with calls
// through a forwarding-reference callee (cpp11_forwarding_ref_callee_call).
//
// Header-free and non-vacuous (assertion 2 is a deliberately wrong claim that
// must FAIL).

extern "C" void __CPROVER_assert(int, const char *);

template <class F, class... A>
int invk(F f, A &&...a)
{
  return f(static_cast<A &&>(a)...);
}

struct C
{
  int operator()(int a, int b) const
  {
    return a * 10 + b;
  }
};

int main()
{
  C c;
  int r = invk(c, 3, 7);
  __CPROVER_assert(r == 37, "forwarding-reference pack forwards correctly");
  __CPROVER_assert(r == 0, "WRONG must FAIL");
  return 0;
}
