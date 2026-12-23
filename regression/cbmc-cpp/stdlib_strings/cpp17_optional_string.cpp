// C++17 std::optional<std::string> construction from a string literal.
//
// This converts the constructor chain of libstdc++'s optional (the
// _Optional_payload/_Optional_base member initializers), including the
// destructibility probe `decltype(declval<T&>().~T())` and base-class
// default member initializers used by implicitly defined constructors.
//
// Found by dog-fooding CBMC's own sources (util/simplify_expr.cpp and
// util/cmdline.cpp both use std::optional<std::string>).  optional<int> is
// covered by cpp17_optional_basic.
extern "C" void __CPROVER_assert(bool, const char *);
#include <optional>
#include <string>

int main()
{
  std::optional<std::string> o("x");
  __CPROVER_assert(o.has_value(), "has value");
  __CPROVER_assert((*o)[0] == 'x', "value");
  return 0;
}
