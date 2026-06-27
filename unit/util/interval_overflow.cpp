/*******************************************************************\

Module: Unit tests for util/interval_overflow.cpp

Author: Michael Tautschnig

\*******************************************************************/

#include <util/bitvector_types.h>
#include <util/interval_overflow.h>
#include <util/mathematical_types.h>

#include <testing-utils/use_catch.h>

TEST_CASE("Overflow predicates over intervals", "[core][util][interval]")
{
  const signedbv_typet s8{8};
  const unsignedbv_typet u8{8};
  using intervalt = integer_intervalt;
  const tvt yes{true};
  const tvt no{false};
  const tvt maybe = tvt::unknown();

  auto binary = [](
                  const irep_idt &id,
                  const typet &type,
                  const intervalt &lhs,
                  const intervalt &rhs)
  { return evaluate_binary_overflow(id, type, lhs, type, rhs); };

  SECTION("Addition")
  {
    CHECK(binary(ID_overflow_plus, s8, intervalt{1, 9}, intervalt{1, 9}) == no);
    CHECK(
      binary(ID_overflow_plus, s8, intervalt{100, 120}, intervalt{100, 120}) ==
      yes);
    CHECK(
      binary(ID_overflow_plus, s8, intervalt{100, 120}, intervalt{0, 100}) ==
      maybe);
    CHECK(
      binary(
        ID_overflow_plus, s8, intervalt{-100, -90}, intervalt{-100, -90}) ==
      yes);
    CHECK(
      binary(ID_overflow_plus, u8, intervalt{200, 250}, intervalt{0, 5}) == no);
    CHECK(
      binary(ID_overflow_plus, u8, intervalt{200, 250}, intervalt{56, 60}) ==
      yes);
    // unset bounds stand for the bounds of the type
    CHECK(binary(ID_overflow_plus, s8, intervalt{}, intervalt{0}) == no);
    CHECK(binary(ID_overflow_plus, s8, intervalt{}, intervalt{1}) == maybe);
  }

  SECTION("Subtraction")
  {
    CHECK(
      binary(ID_overflow_minus, s8, intervalt{1, 9}, intervalt{1, 9}) == no);
    CHECK(
      binary(ID_overflow_minus, s8, intervalt{-100, -90}, intervalt{50, 60}) ==
      yes);
    CHECK(
      binary(ID_overflow_minus, u8, intervalt{5, 9}, intervalt{1, 5}) == no);
    CHECK(
      binary(ID_overflow_minus, u8, intervalt{1, 5}, intervalt{6, 9}) == yes);
    CHECK(
      binary(ID_overflow_minus, u8, intervalt{1, 5}, intervalt{3, 9}) == maybe);
  }

  SECTION("Multiplication")
  {
    CHECK(
      binary(ID_overflow_mult, s8, intervalt{-9, 9}, intervalt{-9, 9}) == no);
    CHECK(
      binary(ID_overflow_mult, s8, intervalt{-20, -12}, intervalt{11, 20}) ==
      yes);
    CHECK(
      binary(ID_overflow_mult, s8, intervalt{-16, -1}, intervalt{-8, 8}) ==
      maybe);
    CHECK(binary(ID_overflow_mult, s8, intervalt{-16}, intervalt{8}) == no);
    CHECK(binary(ID_overflow_mult, s8, intervalt{-16}, intervalt{-8}) == yes);
    CHECK(
      binary(ID_overflow_mult, u8, intervalt{16, 20}, intervalt{16, 20}) ==
      yes);
  }

  SECTION("Division")
  {
    CHECK(binary(ID_overflow_div, s8, intervalt{-128}, intervalt{-1}) == yes);
    CHECK(binary(ID_overflow_div, s8, intervalt{}, intervalt{-1}) == maybe);
    CHECK(
      binary(ID_overflow_div, s8, intervalt{-128}, intervalt{-5, 5}) == maybe);
    CHECK(binary(ID_overflow_div, s8, intervalt{-127, 127}, intervalt{}) == no);
    CHECK(binary(ID_overflow_div, s8, intervalt{}, intervalt{1, 9}) == no);
    CHECK(binary(ID_overflow_div, s8, intervalt{}, intervalt{-9, -2}) == no);
    CHECK(binary(ID_overflow_div, u8, intervalt{}, intervalt{}) == no);
  }

  SECTION("Left shift")
  {
    // a negative distance is not an overflow
    CHECK(binary(ID_overflow_shl, s8, intervalt{100}, intervalt{-8, -1}) == no);
    CHECK(binary(ID_overflow_shl, s8, intervalt{1, 3}, intervalt{0, 5}) == no);
    CHECK(
      binary(ID_overflow_shl, s8, intervalt{1, 3}, intervalt{0, 6}) == maybe);
    CHECK(binary(ID_overflow_shl, s8, intervalt{2, 3}, intervalt{7, 8}) == yes);
    CHECK(binary(ID_overflow_shl, s8, intervalt{-2, -1}, intervalt{6}) == no);
    CHECK(
      binary(ID_overflow_shl, s8, intervalt{-2, -1}, intervalt{7}) == maybe);
    CHECK(binary(ID_overflow_shl, u8, intervalt{1}, intervalt{7}) == no);
    CHECK(binary(ID_overflow_shl, u8, intervalt{1}, intervalt{8}) == yes);
    // a distance greater than the width overflows unless the value is zero
    CHECK(binary(ID_overflow_shl, s8, intervalt{0}, intervalt{9, 20}) == no);
    CHECK(
      binary(ID_overflow_shl, s8, intervalt{1, 5}, intervalt{9, 20}) == yes);
    CHECK(
      binary(ID_overflow_shl, s8, intervalt{0, 5}, intervalt{9, 20}) == maybe);
    CHECK(
      binary(ID_overflow_shl, s8, intervalt{1, 5}, intervalt{-1, 9}) == maybe);
    // the distance may have a different type
    CHECK(
      evaluate_binary_overflow(
        ID_overflow_shl, s8, intervalt{1, 3}, u8, intervalt{0, 5}) == no);
  }

  SECTION("Negation")
  {
    CHECK(evaluate_unary_minus_overflow(s8, intervalt{-127, 127}) == no);
    CHECK(evaluate_unary_minus_overflow(s8, intervalt{-128}) == yes);
    CHECK(evaluate_unary_minus_overflow(s8, intervalt{}) == maybe);
    CHECK(evaluate_unary_minus_overflow(u8, intervalt{0}) == no);
    CHECK(evaluate_unary_minus_overflow(u8, intervalt{1, 255}) == yes);
  }

  SECTION("Unsupported predicates and types")
  {
    CHECK(binary(ID_plus, s8, intervalt{1}, intervalt{1}) == maybe);
    CHECK(
      binary(ID_overflow_plus, integer_typet{}, intervalt{1}, intervalt{1}) ==
      maybe);
    CHECK(
      evaluate_binary_overflow(
        ID_overflow_plus, s8, intervalt{1}, u8, intervalt{1}) == maybe);
    CHECK(
      evaluate_unary_minus_overflow(integer_typet{}, intervalt{1}) == maybe);
    // values outside the type's range cannot occur
    CHECK(
      binary(ID_overflow_plus, s8, intervalt{200, 300}, intervalt{0}) == maybe);
  }
}
