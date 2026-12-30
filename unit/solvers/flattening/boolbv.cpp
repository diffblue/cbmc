/*******************************************************************\

Module: Unit tests for boolbvt

Author: Daniel Kroening

\*******************************************************************/

/// \file
/// Unit tests for boolbvt

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cout_message.h>
#include <util/namespace.h>
#include <util/std_expr.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

SCENARIO("boolbvt", "[core][solvers][flattening][boolbvt]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  GIVEN("A satisfiable bit-vector formula f")
  {
    satcheckt satcheck(message_handler);
    boolbvt boolbv(empty_namespace, satcheck, message_handler);

    unsignedbv_typet u32(32);
    boolbv << equal_exprt(symbol_exprt("x", u32), from_integer(10, u32));

    THEN("is indeed satisfiable")
    {
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
    THEN("is unsatisfiable under an inconsistent assumption")
    {
      auto assumption =
        equal_exprt(symbol_exprt("x", u32), from_integer(11, u32));
      REQUIRE(
        boolbv(assumption) == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

SCENARIO("boolbvt floor_mod", "[core][solvers][flattening][boolbvt]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  // the flattening of (a floor_mod b) = expected is satisfiable
  auto holds = [&](const exprt &a, const exprt &b, const exprt &expected)
  {
    satcheckt satcheck(message_handler);
    boolbvt boolbv(empty_namespace, satcheck, message_handler);
    boolbv << equal_exprt(floor_mod_exprt{a, b}, expected);
    return boolbv() == decision_proceduret::resultt::D_SATISFIABLE;
  };

  GIVEN("signed operands")
  {
    signedbv_typet s8(8);
    auto c = [&](int i) { return from_integer(i, s8); };

    THEN("the result has the sign of the divisor")
    {
      REQUIRE(holds(c(7), c(3), c(1)));
      REQUIRE(holds(c(-7), c(3), c(2)));
      REQUIRE(holds(c(7), c(-3), c(-2)));
      REQUIRE(holds(c(-7), c(-3), c(-1)));
      REQUIRE(holds(c(6), c(-3), c(0)));
      REQUIRE(holds(c(-6), c(3), c(0)));
      REQUIRE(holds(c(0), c(-3), c(0)));
    }

    THEN("it differs from the truncating mod for mixed signs")
    {
      REQUIRE_FALSE(holds(c(-7), c(3), c(-1)));
      REQUIRE_FALSE(holds(c(7), c(-3), c(1)));
    }

    THEN("it holds for symbolic operands")
    {
      // for a positive divisor, the result is never negative
      satcheckt satcheck(message_handler);
      boolbvt boolbv(empty_namespace, satcheck, message_handler);
      symbol_exprt x{"x", s8};
      boolbv << binary_relation_exprt{floor_mod_exprt{x, c(3)}, ID_lt, c(0)};
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("unsigned operands")
  {
    unsignedbv_typet u8(8);
    auto c = [&](int i) { return from_integer(i, u8); };

    THEN("the result is the remainder")
    {
      REQUIRE(holds(c(7), c(3), c(1)));
      REQUIRE(holds(c(250), c(7), c(5)));
      REQUIRE_FALSE(holds(c(7), c(3), c(2)));
    }
  }
}

/// Whether shl_overflow(x, d) holds exactly when shifting x by d in a 32-bit
/// type gives a value outside the range of \p operand_type, for all x of
/// \p operand_type and all non-negative d of \p distance_type. A shift by a
/// negative distance is not an overflow. The 32-bit type holds the result of
/// any shift of the operand and distance types used below.
static bool shl_overflow_matches_wide_shift(
  const integer_bitvector_typet &operand_type,
  const integer_bitvector_typet &distance_type)
{
  satcheckt satcheck{null_message_handler};
  boolbvt boolbv{empty_namespace, satcheck, null_message_handler};
  const signedbv_typet wide_type{32};
  const symbol_exprt x{"x", operand_type};
  const symbol_exprt d{"d", distance_type};
  const shl_exprt wide_shift{
    typecast_exprt{x, wide_type}, typecast_exprt{d, wide_type}};
  const and_exprt reference{
    binary_relation_exprt{d, ID_ge, from_integer(0, distance_type)},
    or_exprt{
      binary_relation_exprt{
        wide_shift, ID_lt, from_integer(operand_type.smallest(), wide_type)},
      binary_relation_exprt{
        wide_shift, ID_gt, from_integer(operand_type.largest(), wide_type)}}};
  boolbv << notequal_exprt{shl_overflow_exprt{x, d}, reference};
  return boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE;
}

SCENARIO("boolbvt shl_overflow", "[core][solvers][flattening][boolbvt]")
{
  GIVEN("a signed distance too narrow to hold the operand width")
  {
    // address_bits(8) + 1 = 4 signed bits cannot hold the operand width, 8
    const signedbv_typet distance_type{4};

    THEN("1 << 0 does not overflow")
    {
      satcheckt satcheck{null_message_handler};
      boolbvt boolbv{empty_namespace, satcheck, null_message_handler};
      const signedbv_typet s8{8};
      const symbol_exprt x{"x", s8};
      const symbol_exprt d{"d", distance_type};
      boolbv << equal_exprt{x, from_integer(1, s8)};
      boolbv << equal_exprt{d, from_integer(0, distance_type)};
      boolbv << shl_overflow_exprt{x, d};
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }

    THEN("overflow matches a shift in a wider type")
    {
      CHECK(shl_overflow_matches_wide_shift(signedbv_typet{8}, distance_type));
      CHECK(
        shl_overflow_matches_wide_shift(unsignedbv_typet{8}, distance_type));
      // likewise, 5 signed bits cannot hold 16
      CHECK(
        shl_overflow_matches_wide_shift(signedbv_typet{16}, signedbv_typet{5}));
    }
  }

  GIVEN("an unsigned distance that can exceed the operand width")
  {
    THEN("overflow matches a shift in a wider type")
    {
      CHECK(shl_overflow_matches_wide_shift(
        signedbv_typet{8}, unsignedbv_typet{4}));
      CHECK(shl_overflow_matches_wide_shift(
        unsignedbv_typet{8}, unsignedbv_typet{4}));
    }
  }
}

SCENARIO(
  "boolbvt convert_let with a byte_update in an unbounded array value",
  "[core][solvers][flattening][boolbvt]")
{
  // A let-bound symbol of unbounded array type whose value still contains a
  // byte_update operator must have that operator lowered before it is handed
  // to the array theory: boolbvt::convert_let computes a lowered value but,
  // before the fix, passed the un-lowered value to record_array_let_binding,
  // tripping `DATA_INVARIANT(false, "byte_update should be removed before
  // collect_arrays")` in collect_arrays.  This pins that fix.
  GIVEN("a let binding an unbounded array to a byte_update expression")
  {
    config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
    config.ansi_c.set_arch_spec_x86_64();
    satcheckt satcheck{null_message_handler};
    symbol_tablet symbol_table;
    namespacet ns{symbol_table};
    boolbvt boolbv{ns, satcheck, null_message_handler};

    const unsignedbv_typet u8{8};
    // non-constant size => unbounded array
    const array_typet array_type{u8, symbol_exprt{"N", size_type()}};
    const symbol_exprt a{"a", array_type};
    const symbol_exprt x{"x", u8};

    const symbol_exprt b{"b", array_type};
    const exprt array_value = byte_update_exprt{
      ID_byte_update_little_endian,
      b,
      from_integer(0, c_index_type()),
      x,
      /* bits_per_byte */ 8};

    const let_exprt let{
      a,
      array_value,
      equal_exprt{index_exprt{a, from_integer(0, c_index_type())}, x}};

    THEN("the let converts without tripping a DATA_INVARIANT")
    {
      boolbv << let;
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }
}
