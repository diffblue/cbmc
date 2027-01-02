/*******************************************************************\

Module: Unit tests for the condition builders of goto_check_c

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for the condition builders that goto_check_c shares with
/// cprover's c_safety_checks

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/config.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <ansi-c/goto-conversion/goto_check_c.h>
#include <testing-utils/use_catch.h>

TEST_CASE(
  "integer_overflow_properties splits n-ary operations",
  "[core][ansi-c][goto_check_c]")
{
  const signedbv_typet int_type{32};
  const symbol_exprt a{"a", int_type};
  const symbol_exprt b{"b", int_type};
  const symbol_exprt c{"c", int_type};

  // the C front end produces nested binary operations; other front ends and
  // the simplifier may produce n-ary ones
  const multi_ary_exprt sum{ID_plus, {a, b, c}, int_type};

  const auto properties = integer_overflow_properties(sum, ID_C);

  // one property per partial result
  REQUIRE(properties.size() == 2);
  REQUIRE(
    properties[0].condition == not_exprt{binary_overflow_exprt{a, ID_plus, b}});
  REQUIRE(
    properties[1].condition ==
    not_exprt{binary_overflow_exprt{plus_exprt{a, b}, ID_plus, c}});

  for(const auto &property : properties)
  {
    REQUIRE(property.description == "arithmetic overflow on signed +");
    REQUIRE(property.property_class == "overflow");
    REQUIRE_FALSE(property.is_fatal);
  }
}

TEST_CASE(
  "integer_overflow_properties skips pointer differences",
  "[core][ansi-c][goto_check_c]")
{
  const signedbv_typet int_type{32};
  const pointer_typet int_pointer_type{int_type, 64};
  const symbol_exprt p{"p", int_pointer_type};
  const symbol_exprt q{"q", int_pointer_type};

  // p - q has an integer type, but overflow-(p, q) would compare the
  // pointers as unsigned numbers
  minus_exprt difference{p, q};
  difference.type() = signedbv_typet{64};
  REQUIRE(integer_overflow_properties(difference, ID_C).empty());

  // an integer subtraction is checked
  const symbol_exprt x{"x", int_type};
  REQUIRE(integer_overflow_properties(minus_exprt{x, x}, ID_C).size() == 1);
}

TEST_CASE(
  "mod_overflow_properties checks INT_MIN % -1",
  "[core][ansi-c][goto_check_c]")
{
  const signedbv_typet int_type{32};
  const symbol_exprt x{"x", int_type};
  const symbol_exprt y{"y", int_type};

  const auto properties = mod_overflow_properties(mod_exprt{x, y});
  REQUIRE(properties.size() == 1);
  REQUIRE(
    properties[0].condition ==
    or_exprt{
      notequal_exprt{x, int_type.smallest_expr()},
      notequal_exprt{y, from_integer(-1, int_type)}});
  REQUIRE(
    properties[0].description == "result of signed mod is not representable");
  REQUIRE(properties[0].property_class == "overflow");

  const unsignedbv_typet unsigned_type{32};
  const symbol_exprt u{"u", unsigned_type};
  REQUIRE(mod_overflow_properties(mod_exprt{u, u}).empty());
}

TEST_CASE(
  "integer_overflow_properties: shifting into the sign bit",
  "[core][ansi-c][goto_check_c]")
{
  const auto saved_c_standard = config.ansi_c.c_standard;

  symbol_tablet symbol_table;
  const namespacet ns{symbol_table};
  const signedbv_typet int_type{32};

  // 1 << 31 shifts a 1 into the sign bit
  const shl_exprt shl{from_integer(1, int_type), from_integer(31, int_type)};

  auto no_overflow = [&](configt::ansi_ct::c_standardt c_standard)
  {
    config.ansi_c.c_standard = c_standard;
    const auto properties = integer_overflow_properties(shl, ID_C);
    REQUIRE(properties.size() == 1);
    REQUIRE(properties[0].description == "arithmetic overflow on signed shl");
    return simplify_expr(properties[0].condition, ns);
  };

  // implementation-defined in C89, undefined in C99 and later
  REQUIRE(no_overflow(configt::ansi_ct::c_standardt::C89) == true);
  REQUIRE(no_overflow(configt::ansi_ct::c_standardt::C99) == false);
  REQUIRE(no_overflow(configt::ansi_ct::c_standardt::C11) == false);
  REQUIRE(no_overflow(configt::ansi_ct::c_standardt::C17) == false);
  REQUIRE(no_overflow(configt::ansi_ct::c_standardt::C23) == false);

  config.ansi_c.c_standard = saved_c_standard;
}

TEST_CASE("undefined_shift_properties", "[core][ansi-c][goto_check_c]")
{
  const signedbv_typet int_type{32};
  const unsignedbv_typet unsigned_type{32};
  const symbol_exprt x{"x", int_type};
  const symbol_exprt d{"d", int_type};
  const symbol_exprt u{"u", unsigned_type};

  const auto signed_shl = undefined_shift_properties(shl_exprt{x, d});
  REQUIRE(signed_shl.size() == 3);
  REQUIRE(signed_shl[0].description == "shift distance is negative");
  REQUIRE(signed_shl[1].description == "shift distance too large");
  REQUIRE(signed_shl[2].description == "shift operand is negative");
  for(const auto &property : signed_shl)
  {
    REQUIRE(property.property_class == "undefined-shift");
    REQUIRE(property.is_fatal);
  }

  // no negative distance, no shift of a negative value
  const auto unsigned_shl = undefined_shift_properties(shl_exprt{x, u});
  REQUIRE(unsigned_shl.size() == 2);
  REQUIRE(unsigned_shl[0].description == "shift distance too large");
  REQUIRE(unsigned_shl[1].description == "shift operand is negative");

  const auto right_shift = undefined_shift_properties(lshr_exprt{u, d});
  REQUIRE(right_shift.size() == 2);
  REQUIRE(right_shift[0].description == "shift distance is negative");
  REQUIRE(right_shift[1].description == "shift distance too large");
}
