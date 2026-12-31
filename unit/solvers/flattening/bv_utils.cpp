/*******************************************************************\

Module: Unit tests for bv_utilst

Author: Daniel Kroening

\*******************************************************************/

/// \file
/// Unit tests for bv_utilst

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/cout_message.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/flattening/bv_utils.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#include <algorithm>
#include <string>
#include <vector>

SCENARIO("1-bit signed less-than", "[core][solvers][flattening][bv_utils]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  GIVEN("Two 1-bit signed bitvector symbols")
  {
    satcheckt satcheck(message_handler);
    symbol_tablet symbol_table;
    namespacet ns(symbol_table);
    boolbvt boolbv(ns, satcheck, message_handler);

    signedbv_typet s1(1);
    auto x = symbol_exprt("x", s1);
    auto y = symbol_exprt("y", s1);

    THEN("-1 < 0 is satisfiable")
    {
      // x = -1, y = 0, x < y
      boolbv << equal_exprt(x, from_integer(-1, s1));
      boolbv << equal_exprt(y, from_integer(0, s1));
      boolbv << less_than_exprt(x, y);
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }

    THEN("0 < -1 is unsatisfiable")
    {
      boolbv << equal_exprt(x, from_integer(0, s1));
      boolbv << equal_exprt(y, from_integer(-1, s1));
      boolbv << less_than_exprt(x, y);
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }

    THEN("-1 <= -1 is satisfiable")
    {
      boolbv << equal_exprt(x, from_integer(-1, s1));
      boolbv << equal_exprt(y, from_integer(-1, s1));
      boolbv << less_than_or_equal_exprt(x, y);
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }

    THEN("-1 < -1 is unsatisfiable")
    {
      boolbv << equal_exprt(x, from_integer(-1, s1));
      boolbv << equal_exprt(y, from_integer(-1, s1));
      boolbv << less_than_exprt(x, y);
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }

    THEN("x < y is satisfiable for symbolic 1-bit signed values")
    {
      boolbv << less_than_exprt(x, y);
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }

    THEN("x <= y is satisfiable for symbolic 1-bit signed values")
    {
      boolbv << less_than_or_equal_exprt(x, y);
      REQUIRE(boolbv() == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }
}

SCENARIO(
  "unsigned_divider folds constant operands",
  "[core][solvers][flattening][bv_utils]")
{
  GIVEN("a bv_utilst over a SAT back-end")
  {
    satcheckt satcheck(null_message_handler);
    bv_utilst bv_utils(satcheck);
    const std::size_t width = 32;

    WHEN("dividing two constants 100 / 7")
    {
      bvt res, rem;
      bv_utils.divider(
        bv_utilst::build_constant(100, width),
        bv_utilst::build_constant(7, width),
        res,
        rem,
        bv_utilst::representationt::UNSIGNED);

      THEN("the result is constant (no fresh variables) and correct")
      {
        REQUIRE(bv_utilst::is_constant(res));
        REQUIRE(bv_utilst::is_constant(rem));
        REQUIRE(res == bv_utilst::build_constant(14, width));
        REQUIRE(rem == bv_utilst::build_constant(2, width));
      }
    }

    WHEN("dividing a constant by a non-constant divisor")
    {
      bvt res, rem;
      bv_utils.divider(
        bv_utilst::build_constant(100, width),
        satcheck.new_variables(width),
        res,
        rem,
        bv_utilst::representationt::UNSIGNED);

      THEN("the fast path is bypassed and the result is non-constant")
      {
        // The is_constant(op0) && is_constant(op1) guard must remain
        // a conjunction: a non-constant divisor must not be folded.
        REQUIRE_FALSE(bv_utilst::is_constant(res));
        REQUIRE_FALSE(bv_utilst::is_constant(rem));
      }
    }

    WHEN("exact division 100 / 5")
    {
      bvt res, rem;
      bv_utils.divider(
        bv_utilst::build_constant(100, width),
        bv_utilst::build_constant(5, width),
        res,
        rem,
        bv_utilst::representationt::UNSIGNED);

      THEN("the result is constant with quotient 20 and rem 0")
      {
        REQUIRE(bv_utilst::is_constant(res));
        REQUIRE(bv_utilst::is_constant(rem));
        REQUIRE(res == bv_utilst::build_constant(20, width));
        REQUIRE(rem == bv_utilst::build_constant(0, width));
      }
    }

    WHEN("dividing by one")
    {
      bvt res, rem;
      bv_utils.divider(
        bv_utilst::build_constant(100, width),
        bv_utilst::build_constant(1, width),
        res,
        rem,
        bv_utilst::representationt::UNSIGNED);

      THEN("res equals the numerator and rem is zero")
      {
        REQUIRE(bv_utilst::is_constant(res));
        REQUIRE(bv_utilst::is_constant(rem));
        REQUIRE(res == bv_utilst::build_constant(100, width));
        REQUIRE(rem == bv_utilst::build_constant(0, width));
      }
    }

    WHEN("dividing a constant by a constant zero")
    {
      bvt res, rem;
      bv_utils.divider(
        bv_utilst::build_constant(100, width),
        bv_utilst::build_constant(0, width),
        res,
        rem,
        bv_utilst::representationt::UNSIGNED);

      THEN("the fall-through (nondeterministic) encoding is used")
      {
        // division by zero must not be folded; it keeps fresh variables
        REQUIRE_FALSE(bv_utilst::is_constant(res));
        REQUIRE_FALSE(bv_utilst::is_constant(rem));
      }
    }
  }
}

SCENARIO(
  "multipliers compute the product modulo 2^width",
  "[core][solvers][flattening][bv_utils]")
{
  const std::size_t width = 4;
  const mp_integer modulus = power(2, width);

  for(const auto rep :
      {bv_utilst::representationt::SIGNED,
       bv_utilst::representationt::UNSIGNED})
  {
    for(mp_integer a = 0; a < modulus; ++a)
    {
      for(mp_integer b = 0; b < modulus; ++b)
      {
        satcheckt satcheck(null_message_handler);
        bv_utilst bv_utils(satcheck);
        const bvt a_constant = bv_utilst::build_constant(a, width);
        const bvt b_constant = bv_utilst::build_constant(b, width);
        const bvt x = satcheck.new_variables(width);
        const bvt y = satcheck.new_variables(width);
        satcheck.l_set_to_true(bv_utils.equal(x, a_constant));
        satcheck.l_set_to_true(bv_utils.equal(y, b_constant));

        // non-constant operands, and a constant one in either position, which
        // the multiplier may negate
        const std::vector<bvt> products{
          bv_utils.multiplier(x, y, rep),
          bv_utils.multiplier(x, b_constant, rep),
          bv_utils.multiplier(a_constant, y, rep)};

        REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);

        const bvt expected =
          bv_utilst::build_constant((a * b) % modulus, width);
        for(const auto &product : products)
        {
          REQUIRE(product.size() == width);
          for(std::size_t i = 0; i < width; ++i)
            REQUIRE(satcheck.l_get(product[i]) == satcheck.l_get(expected[i]));
        }
      }
    }
  }
}

/// Expected bit of a shift or rotate, computed on mp_integer.
/// \param x: the value that is shifted or rotated
/// \param width: the width of \p x
/// \param s: kind of shift or rotate
/// \param distance: the shift or rotate distance
/// \param i: index of the result bit
/// \return bit \p i of the result
static bool shifted_bit(
  const mp_integer &x,
  const std::size_t width,
  const bv_utilst::shiftt s,
  const mp_integer &distance,
  const std::size_t i)
{
  const mp_integer n = i, w = width;

  // the index of the bit of x that ends up at index i, or -1 for 0
  mp_integer j = -1;
  switch(s)
  {
  case bv_utilst::shiftt::SHIFT_LEFT:
    j = n - distance;
    break;
  case bv_utilst::shiftt::SHIFT_LRIGHT:
    if(n + distance < w)
      j = n + distance;
    break;
  case bv_utilst::shiftt::SHIFT_ARIGHT:
    j = std::min(n + distance, w - 1);
    break;
  case bv_utilst::shiftt::ROTATE_LEFT:
    j = (n + w - distance % w) % w;
    break;
  case bv_utilst::shiftt::ROTATE_RIGHT:
    j = (n + distance) % w;
    break;
  }

  return j >= 0 && (x / power(2, j)) % 2 == 1;
}

SCENARIO(
  "shifts and rotates by distances wider than std::size_t",
  "[core][solvers][flattening][bv_utils]")
{
  const std::size_t dist_width = 70;
  const mp_integer p63 = power(2, 63), p64 = power(2, 64), p65 = power(2, 65);
  const std::vector<mp_integer> distances = {
    0,
    1,
    2,
    5,
    p63,
    p64,
    p65,
    p65 + p64,
    p64 + 3,
    power(2, 69),
    power(2, dist_width) - 1};

  for(const std::size_t width : {1, 3, 4, 8, 64})
  {
    // the top and the bottom bit are set
    const mp_integer x_value = width == 1 ? 1 : power(2, width - 1) + 1;

    for(const auto s :
        {bv_utilst::shiftt::SHIFT_LEFT,
         bv_utilst::shiftt::SHIFT_LRIGHT,
         bv_utilst::shiftt::SHIFT_ARIGHT,
         bv_utilst::shiftt::ROTATE_LEFT,
         bv_utilst::shiftt::ROTATE_RIGHT})
    {
      for(const auto &distance : distances)
      {
        for(const bool symbolic_distance : {false, true})
        {
          satcheckt satcheck(null_message_handler);
          bv_utilst bv_utils(satcheck);
          const bvt x = satcheck.new_variables(width);
          satcheck.l_set_to_true(
            bv_utils.equal(x, bv_utilst::build_constant(x_value, width)));

          const bvt dist_constant =
            bv_utilst::build_constant(distance, dist_width);
          bvt dist = dist_constant;
          if(symbolic_distance)
          {
            dist = satcheck.new_variables(dist_width);
            satcheck.l_set_to_true(bv_utils.equal(dist, dist_constant));
          }

          const bvt result = bv_utils.shift(x, s, dist);
          REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);

          REQUIRE(result.size() == width);
          for(std::size_t i = 0; i < width; ++i)
          {
            REQUIRE(
              satcheck.l_get(result[i]).is_true() ==
              shifted_bit(x_value, width, s, distance, i));
          }
        }
      }
    }
  }
}

SCENARIO(
  "symbolic shift distances agree with constant ones",
  "[core][solvers][flattening][bv_utils]")
{
  // One character per distance bit, least significant first: 's' is a
  // fresh variable, '0' and '1' are constants. The patterns put symbolic
  // and constant bits into the stages that shift by at least the width.
  const std::vector<std::string> patterns = {
    "s", "1", "ssssss", "sss000", "ss0s0s", "s0ss1s", "1sssss"};

  for(const std::size_t width : {1, 2, 3, 4, 5, 7, 8, 9})
  {
    for(const auto s :
        {bv_utilst::shiftt::SHIFT_LEFT,
         bv_utilst::shiftt::SHIFT_LRIGHT,
         bv_utilst::shiftt::SHIFT_ARIGHT,
         bv_utilst::shiftt::ROTATE_LEFT,
         bv_utilst::shiftt::ROTATE_RIGHT})
    {
      for(const auto &pattern : patterns)
      {
        satcheckt satcheck(null_message_handler);
        bv_utilst bv_utils(satcheck);
        const bvt x = satcheck.new_variables(width);
        bvt dist;
        for(const char c : pattern)
        {
          dist.push_back(
            c == 's' ? satcheck.new_variable() : const_literal(c == '1'));
        }

        const bvt result = bv_utils.shift(x, s, dist);
        REQUIRE(result.size() == width);

        // the result differs from the constant-distance shift by the
        // value of dist for some value of dist
        bvt mismatches;
        for(std::size_t value = 0; value < (std::size_t{1} << dist.size());
            ++value)
        {
          mismatches.push_back(satcheck.land(
            bv_utils.equal(dist, bv_utilst::build_constant(value, dist.size())),
            !bv_utils.equal(result, bv_utilst::shift(x, s, value))));
        }
        satcheck.l_set_to_true(satcheck.lor(mismatches));

        REQUIRE(satcheck.prop_solve() == propt::resultt::P_UNSATISFIABLE);
      }
    }
  }
}

SCENARIO(
  "shifts by wide symbolic distances share the saturated stages",
  "[core][solvers][flattening][bv_utils]")
{
  const std::size_t dist_width = 64;

  for(const std::size_t width : {24, 32})
  {
    for(const auto s :
        {bv_utilst::shiftt::SHIFT_LEFT,
         bv_utilst::shiftt::SHIFT_LRIGHT,
         bv_utilst::shiftt::SHIFT_ARIGHT})
    {
      satcheckt satcheck(null_message_handler);
      bv_utilst bv_utils(satcheck);
      const bvt x = satcheck.new_variables(width);
      const bvt dist = satcheck.new_variables(dist_width);
      const std::size_t variables_before = satcheck.no_variables();

      bv_utils.shift(x, s, dist);

      // The address_bits(width) stages that shift by less than the width
      // add at most width variables each. The remaining stages share one
      // disjunction of their distance bits and one select per bit, instead
      // of width selects per stage (2048 variables for a 32-bit shl).
      const std::size_t bound = (address_bits(width) + 1) * width + 1;
      REQUIRE(satcheck.no_variables() - variables_before <= bound);
    }
  }
}

SCENARIO(
  "barrel shifter stage distances do not wrap around",
  "[core][solvers][flattening][bv_utils]")
{
  for(const std::size_t width : {0, 1, 2, 3, 4, 5, 8, 63, 64, 65, 100})
  {
    // the stages up to 129 include those for 2^64 and above
    for(std::size_t stage = 0; stage < 130; ++stage)
    {
      const mp_integer distance = power(2, stage);

      const std::size_t shift_distance =
        numeric_cast_v<std::size_t>(std::min(distance, mp_integer{width}));
      for(const auto s :
          {bv_utilst::shiftt::SHIFT_LEFT,
           bv_utilst::shiftt::SHIFT_LRIGHT,
           bv_utilst::shiftt::SHIFT_ARIGHT})
      {
        REQUIRE(
          bv_utilst::shift_stage_distance(s, stage, width) == shift_distance);
      }

      const std::size_t rotate_distance =
        width == 0 ? 0 : numeric_cast_v<std::size_t>(distance % width);
      for(const auto s :
          {bv_utilst::shiftt::ROTATE_LEFT, bv_utilst::shiftt::ROTATE_RIGHT})
      {
        REQUIRE(
          bv_utilst::shift_stage_distance(s, stage, width) == rotate_distance);
      }
    }
  }
}
