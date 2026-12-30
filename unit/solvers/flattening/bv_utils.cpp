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

SCENARIO(
  "formula size of multipliers without overflow",
  "[core][solvers][flattening][bv_utils]")
{
  // The multiplier forms one partial product per bit of one operand that
  // is not constant false. A constant operand is that operand, so the
  // formula size does not depend on the order of the operands.
  // unsigned_divider multiplies its quotient by the divisor, i.e., puts the
  // constant operand second, which gives a larger formula when the operands
  // are not swapped.
  const std::size_t width = 32;

  // number of variables and clauses that x * y adds to the formula when
  // x is unconstrained and y is made by make_y, with y first if y_first
  auto formula_size = [&](auto make_y, bool y_first)
  {
    satcheckt satcheck(null_message_handler);
    bv_utilst bv_utils(satcheck);
    const bvt x = satcheck.new_variables(width);
    const bvt y = make_y(bv_utils, satcheck);
    const std::size_t variables = satcheck.no_variables();
    const std::size_t clauses = satcheck.no_clauses();
    bv_utils.multiplier_no_overflow(
      y_first ? y : x, y_first ? x : y, bv_utilst::representationt::UNSIGNED);
    return std::make_pair(
      satcheck.no_variables() - variables, satcheck.no_clauses() - clauses);
  };

  GIVEN("an unconstrained operand and a constant one")
  {
    auto constant = [&](bv_utilst &, propt &)
    { return bv_utilst::build_constant(7, width); };

    const auto x_first = formula_size(constant, false);
    const auto y_first = formula_size(constant, true);
    INFO(
      x_first.first << " and " << y_first.first << " variables, "
                    << x_first.second << " and " << y_first.second
                    << " clauses");
    REQUIRE(x_first.first == y_first.first);
    REQUIRE(x_first.second == y_first.second);
  }
}

SCENARIO(
  "multipliers and dividers with zero-extended operands",
  "[core][solvers][flattening][bv_utils]")
{
  // operands whose upper bits are constant zeros, as a zero extension gives
  // them, in either position: the multipliers form the partial products
  // from the other operand
  const std::size_t width = 6, narrow = 3;
  const mp_integer modulus = power(2, width);
  auto zero_extended = [&](satcheckt &satcheck, const mp_integer &value)
  {
    bv_utilst bv_utils(satcheck);
    const bvt low = satcheck.new_variables(narrow);
    satcheck.l_set_to_true(
      bv_utils.equal(low, bv_utilst::build_constant(value, narrow)));
    return bv_utils.zero_extension(low, width);
  };
  auto full = [&](satcheckt &satcheck, const mp_integer &value)
  {
    bv_utilst bv_utils(satcheck);
    const bvt result = satcheck.new_variables(width);
    satcheck.l_set_to_true(
      bv_utils.equal(result, bv_utilst::build_constant(value, width)));
    return result;
  };
  auto value_of = [](satcheckt &satcheck, const bvt &bv)
  {
    mp_integer result = 0;
    for(std::size_t i = bv.size(); i > 0; --i)
      result = 2 * result + (satcheck.l_get(bv[i - 1]).is_true() ? 1 : 0);
    return result;
  };

  GIVEN("products with and without overflow")
  {
    for(mp_integer a = 0; a < power(2, narrow); ++a)
    {
      for(mp_integer b = 0; b < modulus; ++b)
      {
        for(const bool narrow_first : {true, false})
        {
          for(const bool no_overflow : {true, false})
          {
            INFO(
              "a = " << integer2string(a) << ", b = " << integer2string(b)
                     << ", narrow_first = " << narrow_first
                     << ", no_overflow = " << no_overflow);
            satcheckt satcheck(null_message_handler);
            bv_utilst bv_utils(satcheck);
            const bvt x = zero_extended(satcheck, a), y = full(satcheck, b);
            const bvt &op0 = narrow_first ? x : y;
            const bvt &op1 = narrow_first ? y : x;
            const auto rep = bv_utilst::representationt::UNSIGNED;
            const bvt product =
              no_overflow ? bv_utils.multiplier_no_overflow(op0, op1, rep)
                          : bv_utils.multiplier(op0, op1, rep);
            const auto result = satcheck.prop_solve();
            if(no_overflow && a * b >= modulus)
              REQUIRE(result == propt::resultt::P_UNSATISFIABLE);
            else
            {
              REQUIRE(result == propt::resultt::P_SATISFIABLE);
              REQUIRE(
                integer2string(value_of(satcheck, product)) ==
                integer2string((a * b) % modulus));
            }
          }
        }
      }
    }
  }

  GIVEN("a division by a zero-extended divisor")
  {
    for(mp_integer a = 0; a < modulus; ++a)
    {
      for(mp_integer b = 1; b < power(2, narrow); ++b)
      {
        INFO("a = " << integer2string(a) << ", b = " << integer2string(b));
        satcheckt satcheck(null_message_handler);
        bv_utilst bv_utils(satcheck);
        bvt quotient, remainder;
        bv_utils.divider(
          full(satcheck, a),
          zero_extended(satcheck, b),
          quotient,
          remainder,
          bv_utilst::representationt::UNSIGNED);
        // the encoding determines the quotient and the remainder
        satcheck.l_set_to_true(satcheck.lor(
          !bv_utils.equal(quotient, bv_utilst::build_constant(a / b, width)),
          !bv_utils.equal(remainder, bv_utilst::build_constant(a % b, width))));
        REQUIRE(satcheck.prop_solve() == propt::resultt::P_UNSATISFIABLE);
      }
    }
  }
}

SCENARIO(
  "formula size of multipliers with a zero-extended operand",
  "[core][solvers][flattening][bv_utils]")
{
  // Both multipliers form the partial products from the unconstrained
  // operand, whatever the order of the operands: 32 partial products with
  // three bits each, which have short carry chains when added up, rather
  // than three partial products of 32 bits.
  const std::size_t width = 32;

  // number of variables and clauses that x * y adds to the formula, where x
  // is unconstrained and y is a zero-extended 3-bit value, y first if y_first
  auto formula_size = [&](bool no_overflow, bool y_first)
  {
    satcheckt satcheck(null_message_handler);
    bv_utilst bv_utils(satcheck);
    const bvt x = satcheck.new_variables(width);
    const bvt y = bv_utils.zero_extension(satcheck.new_variables(3), width);
    const std::size_t variables = satcheck.no_variables();
    const std::size_t clauses = satcheck.no_clauses();
    const bvt &op0 = y_first ? y : x;
    const bvt &op1 = y_first ? x : y;
    if(no_overflow)
    {
      bv_utils.multiplier_no_overflow(
        op0, op1, bv_utilst::representationt::UNSIGNED);
    }
    else
      bv_utils.multiplier(op0, op1, bv_utilst::representationt::UNSIGNED);
    return std::make_pair(
      satcheck.no_variables() - variables, satcheck.no_clauses() - clauses);
  };

  for(const bool no_overflow : {true, false})
  {
    const auto x_first = formula_size(no_overflow, false);
    const auto y_first = formula_size(no_overflow, true);
    INFO(
      "no_overflow = " << no_overflow << ": " << x_first.first << " and "
                       << y_first.first << " variables, " << x_first.second
                       << " and " << y_first.second << " clauses");
    REQUIRE(x_first.first == y_first.first);
    REQUIRE(x_first.second == y_first.second);
    // 32 partial products of three bits take 273 (276 without overflow)
    // variables, three partial products of 32 bits 215 (218): the former
    // take one half adder per partial product more
    REQUIRE(x_first.first > 245);
  }
}
