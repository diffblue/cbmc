// C++17: copy-initializing a std::optional<T> directly from the
// prvalue result of a function-template call (here std::make_pair),
// e.g. `return std::make_pair(1, 2);` into an
// `std::optional<std::pair<int,int>>` return type.
//
// std::make_pair takes its arguments by forwarding reference
// (`_T1&&`).  A prvalue argument (`1`) is bound to that rvalue
// reference by temporary materialization ([conv.rval],
// [class.temporary]): the prvalue becomes a glvalue denoting a
// materialized temporary object, whose address is taken to pass it by
// reference.
//
// Converting that call's prvalue result into the optional uses
// optional's converting constructor template `optional(_Up&&)`.  Per
// [conv.rval]/[class.temporary] a materialized temporary is a glvalue
// denoting an object that has storage, so its address may be taken, also
// when the make_pair call is considered again as the argument of that
// constructor.  Binding the argument via a *named* temporary
// (`auto t = ...; make_pair(t, ...)`) or returning a plain function's pair
// prvalue avoids the materialized-temporary argument of make_pair.
//
// CBMC's own `c_types.cpp` does this when returning
//   std::make_pair(struct_union_typet::componentt{...}, *max_width)
// into an `std::optional<std::pair<componentt, mp_integer>>`.
//
// Checked at the goto-program level (full BMC of std::optional
// exceeds symex memory limits): the goto program must show the
// converting constructor invoked with the make_pair temporary.

#include <optional>
#include <utility>

std::optional<std::pair<int, int>> make_opt_pair()
{
  return std::make_pair(1, 2);
}

int main()
{
  return make_opt_pair().has_value() ? 0 : 1;
}
