// C++17: a class template's forwarding-reference converting constructor
// (the canonical case is std::optional<T>'s `optional(_Up&&)`) must be
// re-deduced per call from the argument's value category
// ([temp.deduct.call]/3), and overload resolution must rank by the
// quality of the argument conversion sequence before falling back to
// the non-template / fewer-template-argument tie-breaker
// ([over.match.best.general]/2, [over.ics.rank]).
//
// Constructing an optional<S> from an *lvalue* S first instantiates the
// converting constructor with `_Up = S&` (parameter `S&`).  A later
// construction from a *prvalue* S needs `_Up = S` (parameter `S&&`):
//
//   (a) The existing `optional(S&)` specialisation cannot bind the
//       prvalue to the non-const lvalue reference `S&`; it is a
//       non-viable candidate ([over.match.viable]), not an error.
//
//   (b) The copy constructor `optional(const optional<S>&)` would need a
//       *second* user-defined conversion S -> optional<S> for its
//       argument ([over.best.ics] forbids chaining two user-defined
//       conversions), so the preference for a non-template candidate
//       ([over.match.best.general]/2) does not make it win.
//
// So the prvalue construction selects the converting constructor
// `optional(S&&)` (an rvalue-reference parameter), while the lvalue
// construction keeps using `optional(S&)`.  The result must not depend on
// the order of the two constructions.
//
// Verified at the goto-program level (full std::optional BMC exceeds
// symex memory limits): the prvalue construction must call the
// rvalue-reference converting constructor and there must be no
// conversion error.

#include <optional>

struct S
{
  int x;
  S(int);
  S(const S &);
  S(S &&);
};

S mk();

std::optional<S> from_lvalue(S &s)
{
  return s; // uses optional(S&)
}

std::optional<S> from_prvalue()
{
  return mk(); // calls optional(S&&): optional(S&) is not viable
}

int main()
{
  return from_prvalue().has_value() ? 0 : 1;
}
