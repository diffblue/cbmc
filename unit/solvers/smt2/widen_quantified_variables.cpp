// Author: Michael Tautschnig

/// \file
/// Unit tests for widen_quantified_variables

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/mathematical_expr.h>
#include <util/std_expr.h>

#include <solvers/smt2/widen_quantified_variables.h>
#include <testing-utils/use_catch.h>

/// An array type with element type \p element and index type \p index,
/// set explicitly, as the default index type depends on the configuration
static array_typet array_type(const typet &element, const typet &index)
{
  array_typet type{element, from_integer(256, index)};
  type.index_type_nonconst() = index;
  return type;
}

/// \return `lower <= var && var <= upper` for a signed \p var and
///   `var <= upper` for an unsigned one, the range constraint that
///   widen_quantified_variables adds
static exprt in_range(
  const symbol_exprt &var,
  const mp_integer &lower,
  const mp_integer &upper)
{
  exprt le = binary_relation_exprt{var, ID_le, from_integer(upper, var.type())};
  if(var.type().id() == ID_unsignedbv)
    return le;
  return and_exprt{
    binary_relation_exprt{var, ID_ge, from_integer(lower, var.type())}, le};
}

TEST_CASE("widen_quantified_variables", "[core][solvers][smt2]")
{
  const unsignedbv_typet u8{8};
  const unsignedbv_typet u16{16};
  const unsignedbv_typet u32{32};
  const unsignedbv_typet u64{64};
  const signedbv_typet s16{16};
  const signedbv_typet s32{32};
  const signedbv_typet s64{64};

  const symbol_exprt a{"a", array_type(s16, s64)};
  const exprt zero = from_integer(0, s16);

  const symbol_exprt x{"x", u32};
  const symbol_exprt x_wide{"x$wide", u64};
  const exprt x_in_range = in_range(x_wide, 0, 0xffffffff);

  SECTION("an unsigned array index is rebound")
  {
    const forall_exprt q{x, equal_exprt{index_exprt{a, x}, zero}};
    const forall_exprt expected{
      x_wide,
      implies_exprt{
        x_in_range,
        equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("a signed array index is rebound as a signed variable")
  {
    const symbol_exprt xs{"x", s32};
    const symbol_exprt xs_wide{"x$wide", s64};
    const forall_exprt q{xs, equal_exprt{index_exprt{a, xs}, zero}};
    const forall_exprt expected{
      xs_wide,
      implies_exprt{
        in_range(xs_wide, -0x80000000ll, 0x7fffffff),
        equal_exprt{index_exprt{a, xs_wide}, zero}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("exists constrains the range by a conjunction")
  {
    const exists_exprt q{x, equal_exprt{index_exprt{a, x}, zero}};
    const exists_exprt expected{
      x_wide,
      and_exprt{
        x_in_range,
        equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("casts of the index that do not change the index value")
  {
    // a[(s64)(u64)x] with x:u32, as for a[(uint64_t)x] in C
    const forall_exprt q1{
      x,
      equal_exprt{
        index_exprt{a, typecast_exprt{typecast_exprt{x, u64}, s64}}, zero}};
    const forall_exprt expected1{
      x_wide,
      implies_exprt{
        x_in_range,
        equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero}}};
    CHECK(widen_quantified_variables(q1) == std::optional<exprt>{expected1});

    // a[(s64)(u32)x] with x:u16: u32 represents every value of u16
    const symbol_exprt x16{"x", u16};
    const symbol_exprt x16_wide{"x$wide", u64};
    const forall_exprt q2{
      x16,
      equal_exprt{
        index_exprt{a, typecast_exprt{typecast_exprt{x16, u32}, s64}}, zero}};
    const forall_exprt expected2{
      x16_wide,
      implies_exprt{
        in_range(x16_wide, 0, 0xffff),
        equal_exprt{index_exprt{a, typecast_exprt{x16_wide, s64}}, zero}}};
    CHECK(widen_quantified_variables(q2) == std::optional<exprt>{expected2});

    // a[(s64)(u64)x] with x:s32, as for a[(size_t)x] in C
    const symbol_exprt xs{"x", s32};
    const symbol_exprt xs_wide{"x$wide", s64};
    const forall_exprt q3{
      xs,
      equal_exprt{
        index_exprt{a, typecast_exprt{typecast_exprt{xs, u64}, s64}}, zero}};
    const forall_exprt expected3{
      xs_wide,
      implies_exprt{
        in_range(xs_wide, -0x80000000ll, 0x7fffffff),
        equal_exprt{index_exprt{a, xs_wide}, zero}}};
    CHECK(widen_quantified_variables(q3) == std::optional<exprt>{expected3});
  }

  SECTION("a narrowing cast of the index is kept, nothing is rebound")
  {
    // a[(s64)(u8)x] with x:u32 reads a[x mod 256]
    const forall_exprt q{
      x,
      equal_exprt{
        index_exprt{a, typecast_exprt{typecast_exprt{x, u8}, s64}}, zero}};
    REQUIRE_FALSE(widen_quantified_variables(q).has_value());
  }

  SECTION("other occurrences of the variable")
  {
    const forall_exprt q{
      x,
      and_exprt{
        equal_exprt{index_exprt{a, x}, zero},
        equal_exprt{x, from_integer(5, u32)},
        equal_exprt{typecast_exprt{x, u64}, from_integer(7, u64)},
        equal_exprt{typecast_exprt{x, u8}, from_integer(1, u8)}}};
    const forall_exprt expected{
      x_wide,
      implies_exprt{
        x_in_range,
        and_exprt{
          equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero},
          equal_exprt{typecast_exprt{x_wide, u32}, from_integer(5, u32)},
          equal_exprt{x_wide, from_integer(7, u64)},
          equal_exprt{typecast_exprt{x_wide, u8}, from_integer(1, u8)}}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("a shift distance keeps its type")
  {
    const symbol_exprt b{"b", array_type(u8, s64)};
    const symbol_exprt c{"c", u8};
    const forall_exprt q{x, equal_exprt{index_exprt{b, x}, shl_exprt{c, x}}};
    const forall_exprt expected{
      x_wide,
      implies_exprt{
        x_in_range,
        equal_exprt{
          index_exprt{b, typecast_exprt{x_wide, s64}},
          shl_exprt{c, typecast_exprt{x_wide, u32}}}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("nested quantifiers")
  {
    const symbol_exprt i{"i", u32};
    const symbol_exprt i_wide{"i$wide", u64};
    const symbol_exprt j{"j", u8};
    const symbol_exprt j_wide{"j$wide", u64};
    const symbol_exprt a2{"a2", array_type(array_type(s16, s64), s64)};
    const forall_exprt q{
      i,
      forall_exprt{
        j,
        binary_relation_exprt{
          index_exprt{index_exprt{a2, i}, j}, ID_ge, zero}}};
    const forall_exprt expected{
      i_wide,
      implies_exprt{
        in_range(i_wide, 0, 0xffffffff),
        forall_exprt{
          j_wide,
          implies_exprt{
            in_range(j_wide, 0, 0xff),
            binary_relation_exprt{
              index_exprt{
                index_exprt{a2, typecast_exprt{i_wide, s64}},
                typecast_exprt{j_wide, s64}},
              ID_ge,
              zero}}}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("only the variables that index arrays are rebound")
  {
    const symbol_exprt z{"z", u32};
    const forall_exprt q{
      {x, z}, equal_exprt{index_exprt{a, x}, typecast_exprt{z, s16}}};
    const forall_exprt expected{
      {x_wide, z},
      implies_exprt{
        x_in_range,
        equal_exprt{
          index_exprt{a, typecast_exprt{x_wide, s64}},
          typecast_exprt{z, s16}}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("nothing is rebound without a wider index type")
  {
    const symbol_exprt x64{"x", u64};
    CHECK_FALSE(widen_quantified_variables(
                  forall_exprt{x64, equal_exprt{index_exprt{a, x64}, zero}})
                  .has_value());

    const symbol_exprt xi{"x", integer_typet{}};
    const symbol_exprt ai{"ai", array_type(s16, integer_typet{})};
    CHECK_FALSE(widen_quantified_variables(
                  forall_exprt{xi, equal_exprt{index_exprt{ai, xi}, zero}})
                  .has_value());

    CHECK_FALSE(widen_quantified_variables(
                  forall_exprt{x, equal_exprt{x, from_integer(5, u32)}})
                  .has_value());

    CHECK_FALSE(widen_quantified_variables(equal_exprt{index_exprt{a, x}, zero})
                  .has_value());
  }

  SECTION("a binder that rebinds the variable is left unchanged")
  {
    const exists_exprt inner{x, equal_exprt{x, from_integer(5, u32)}};
    const forall_exprt q{
      x, and_exprt{equal_exprt{index_exprt{a, x}, zero}, inner}};
    const forall_exprt expected{
      x_wide,
      implies_exprt{
        x_in_range,
        and_exprt{
          equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero},
          inner}}};
    CHECK(widen_quantified_variables(q) == std::optional<exprt>{expected});

    const lambda_exprt lambda{{x}, index_exprt{a, x}};
    const forall_exprt q_lambda{
      x,
      and_exprt{
        equal_exprt{index_exprt{a, x}, zero}, equal_exprt{lambda, lambda}}};
    const forall_exprt expected_lambda{
      x_wide,
      implies_exprt{
        x_in_range,
        and_exprt{
          equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero},
          equal_exprt{lambda, lambda}}}};
    CHECK(
      widen_quantified_variables(q_lambda) ==
      std::optional<exprt>{expected_lambda});
  }

  SECTION("an inner quantifier over the same name is rewritten on its own")
  {
    const forall_exprt q{
      x, exists_exprt{x, equal_exprt{index_exprt{a, x}, zero}}};
    const forall_exprt expected{
      x,
      exists_exprt{
        x_wide,
        and_exprt{
          x_in_range,
          equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero}}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("let values are outside the scope of the let")
  {
    const exprt one = from_integer(1, u32);
    const forall_exprt q{
      x,
      and_exprt{
        equal_exprt{index_exprt{a, x}, zero},
        let_exprt{
          x, plus_exprt{x, one}, equal_exprt{index_exprt{a, x}, zero}}}};
    const forall_exprt expected{
      x_wide,
      implies_exprt{
        x_in_range,
        and_exprt{
          equal_exprt{index_exprt{a, typecast_exprt{x_wide, s64}}, zero},
          let_exprt{
            x,
            plus_exprt{typecast_exprt{x_wide, u32}, one},
            equal_exprt{index_exprt{a, x}, zero}}}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("the new name does not capture a free symbol")
  {
    const symbol_exprt b{"b", array_type(s16, u16)};
    const symbol_exprt x8{"x", u8};
    const symbol_exprt free_x_wide{"x$wide", u16};
    const symbol_exprt x8_wide{"x$wide1", u16};
    const forall_exprt q{
      x8,
      and_exprt{
        equal_exprt{index_exprt{b, typecast_exprt{x8, u16}}, zero},
        equal_exprt{free_x_wide, from_integer(3, u16)}}};
    const forall_exprt expected{
      x8_wide,
      implies_exprt{
        in_range(x8_wide, 0, 0xff),
        and_exprt{
          equal_exprt{index_exprt{b, x8_wide}, zero},
          equal_exprt{free_x_wide, from_integer(3, u16)}}}};
    REQUIRE(widen_quantified_variables(q) == std::optional<exprt>{expected});
  }

  SECTION("a shared quantifier is rewritten once")
  {
    const forall_exprt q{x, equal_exprt{index_exprt{a, x}, zero}};
    const auto result = widen_quantified_variables(and_exprt{q, q});
    REQUIRE(result.has_value());
    REQUIRE(result->id() == ID_and);
    REQUIRE(result->operands().size() == 2);
    CHECK(result->operands()[0] == *widen_quantified_variables(q));
    // the result is shared as well
    CHECK(&result->operands()[0].read() == &result->operands()[1].read());
  }
}
