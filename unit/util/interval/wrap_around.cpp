/*******************************************************************\
 Module: Unit tests for interval arithmetic that wraps around
 Author: Michael Tautschnig
\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/interval.h>

#include <testing-utils/use_catch.h>

TEST_CASE(
  "Interval arithmetic over bit-vectors wraps around",
  "[core][analyses][interval]")
{
  const unsignedbv_typet u8{8};
  const signedbv_typet s8{8};
  auto interval = [](int lower, int upper, const typet &type)
  {
    return constant_interval_exprt{
      from_integer(lower, type), from_integer(upper, type)};
  };
  // the extremes stand for the bounds of the type
  auto bounds = [](const constant_interval_exprt &result)
  {
    const auto &type = to_integer_bitvector_type(result.type());
    auto value = [](const exprt &bound, const mp_integer &extreme)
    {
      return bound.is_constant()
               ? numeric_cast_v<mp_integer>(to_constant_expr(bound))
               : extreme;
    };
    return std::make_pair(
      value(result.get_lower(), type.smallest()),
      value(result.get_upper(), type.largest()));
  };
  using pairt = std::pair<mp_integer, mp_integer>;

  SECTION("Results that do not wrap around are exact")
  {
    CHECK(
      bounds(interval(10, 20, u8).minus(interval(1, 10, u8))) == pairt{0, 19});
    CHECK(
      bounds(interval(-100, 100, s8).plus(interval(1, 27, s8))) ==
      pairt{-99, 127});
    CHECK(
      bounds(interval(-10, 11, s8).multiply(interval(-11, 10, s8))) ==
      pairt{-121, 110});
    CHECK(
      bounds(interval(1, 3, s8).left_shift(interval(2, 5, u8))) ==
      pairt{4, 96});
  }

  SECTION("Results that may wrap around are top")
  {
    CHECK(interval(10, 20, u8).minus(interval(0, 11, u8)).is_top());
    CHECK(interval(100, 120, s8).plus(interval(0, 10, s8)).is_top());
    CHECK(interval(1, 20, s8).multiply(interval(1, 10, s8)).is_top());
    CHECK(interval(1, 5, s8).unary_minus() == interval(-5, -1, s8));
    CHECK(interval(0, 5, u8).unary_minus().is_top());
    CHECK(interval(1, 3, s8).left_shift(interval(6, 7, u8)).is_top());
    // the extremes stand for the bounds of the type
    CHECK(constant_interval_exprt{from_integer(2, s8), max_value_exprt{s8}}
            .plus(interval(1, 1, s8))
            .is_top());
  }

  SECTION("Results that all wrap around equally often are exact")
  {
    CHECK(bounds(interval(1, 5, u8).unary_minus()) == pairt{251, 255});
    CHECK(
      bounds(interval(120, 127, s8).plus(interval(10, 10, s8))) ==
      pairt{-126, -119});
    CHECK(
      bounds(interval(1, 3, u8).left_shift(interval(8, 9, u8))) == pairt{0, 0});
  }
}
