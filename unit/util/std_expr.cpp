/*******************************************************************\

Module: Unit test for std_expr.h/std_expr.cpp

Author: Diffblue Ltd

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

TEST_CASE("for a division expression...", "[unit][util][std_expr]")
{
  auto dividend = from_integer(10, integer_typet());
  auto divisor = from_integer(5, integer_typet());
  auto div = div_exprt(dividend, divisor);

  SECTION("its divisor and dividend have the values assigned to them")
  {
    REQUIRE(div.dividend() == dividend);
    REQUIRE(div.divisor() == divisor);
  }

  SECTION("its type is that of its operands")
  {
    REQUIRE(div.type() == integer_typet());
  }
}

TEST_CASE("object descriptor expression", "[unit][util][std_expr]")
{
  config.ansi_c.set_LP64();

  const namespacet &ns = empty_namespace;

  array_typet array_type(signed_int_type(), from_integer(2, size_type()));
  struct_typet struct_type({{"foo", array_type}});

  SECTION("object descriptors of index expressions")
  {
    const symbol_exprt s("array", array_type);
    // s[1]
    const index_exprt index(s, from_integer(1, c_index_type()));

    object_descriptor_exprt ode;
    ode.build(index, ns);
    REQUIRE(ode.root_object() == s);
    // in LP64 a signed int is 4 bytes
    REQUIRE(simplify_expr(ode.offset(), ns) == from_integer(4, c_index_type()));
  }

  SECTION("object descriptors of member expressions")
  {
    const symbol_exprt s("struct", struct_type);
    // s.foo
    const member_exprt member(s, "foo", array_type);
    // s.foo[1]
    const index_exprt index(member, from_integer(1, c_index_type()));

    object_descriptor_exprt ode;
    ode.build(index, ns);
    REQUIRE(ode.root_object() == s);
    // in LP64 a signed int is 4 bytes
    REQUIRE(simplify_expr(ode.offset(), ns) == from_integer(4, c_index_type()));
  }
}

TEST_CASE("conjuncts", "[unit][util][std_expr]")
{
  const symbol_exprt a{"a", bool_typet{}};
  const symbol_exprt b{"b", bool_typet{}};
  const symbol_exprt c{"c", bool_typet{}};
  const symbol_exprt d{"d", bool_typet{}};

  SECTION("an expression that is not a conjunction is its own conjunct")
  {
    REQUIRE(conjuncts(a) == exprt::operandst{a});
    REQUIRE(conjuncts(or_exprt{a, b}) == exprt::operandst{or_exprt{a, b}});
    REQUIRE(conjuncts(true_exprt{}) == exprt::operandst{true_exprt{}});
  }

  SECTION("nested conjunctions are flattened, in order")
  {
    const and_exprt e{and_exprt{a, b}, or_exprt{c, d}, and_exprt{c, d}};
    REQUIRE(conjuncts(e) == exprt::operandst{a, b, or_exprt{c, d}, c, d});
  }

  SECTION("conjunction is the inverse")
  {
    const and_exprt e{a, b, c};
    REQUIRE(conjunction(conjuncts(e)) == e);
  }

  SECTION("constants are kept")
  {
    const and_exprt e{a, true_exprt{}};
    REQUIRE(conjuncts(e) == exprt::operandst{a, true_exprt{}});
  }
}
