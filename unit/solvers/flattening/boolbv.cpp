/*******************************************************************\

Module: Unit tests for boolbvt

Author: Daniel Kroening

\*******************************************************************/

/// \file
/// Unit tests for boolbvt

#include <util/arith_tools.h>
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

/// Whether \p formula is satisfiable for the array theory of a fresh solver,
/// which represents all arrays when \p all_arrays is true, else those of
/// non-constant size.
static decision_proceduret::resultt
array_theory_solve(const exprt &formula, bool all_arrays)
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  satcheckt satcheck{null_message_handler};
  boolbvt boolbv{ns, satcheck, null_message_handler};
  if(all_arrays)
    boolbv.unbounded_array = boolbvt::unbounded_arrayt::U_ALL;
  boolbv << formula;
  return boolbv();
}

SCENARIO(
  "array theory: array_of constrains the indices below its size",
  "[core][solvers][flattening][boolbvt][arrays]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();
  const auto sat = decision_proceduret::resultt::D_SATISFIABLE;
  const auto unsat = decision_proceduret::resultt::D_UNSATISFIABLE;

  const unsignedbv_typet u8{8};
  const exprt five = from_integer(5, u8);
  const symbol_exprt i{"i", c_index_type()};

  GIVEN("an array_of of non-constant size n, which is 3")
  {
    const symbol_exprt n{"n", size_type()};
    const array_of_exprt array_of{five, array_typet{u8, n}};
    const exprt n_is_3 = equal_exprt{n, from_integer(3, size_type())};
    const auto element_differs_at = [&](const exprt &index)
    {
      return and_exprt{
        n_is_3,
        equal_exprt{i, index},
        notequal_exprt{index_exprt{array_of, i}, five}};
    };

    THEN("its elements below the size are its value")
    {
      REQUIRE(
        array_theory_solve(
          element_differs_at(from_integer(0, c_index_type())), false) == unsat);
      REQUIRE(
        array_theory_solve(
          element_differs_at(from_integer(2, c_index_type())), false) == unsat);
    }
    THEN("its elements beyond the size are unconstrained")
    {
      REQUIRE(
        array_theory_solve(
          element_differs_at(from_integer(3, c_index_type())), false) == sat);
      REQUIRE(
        array_theory_solve(
          element_differs_at(from_integer(-1, c_index_type())), false) == sat);
    }
    THEN("an element beyond the size is the same at equal indices")
    {
      const symbol_exprt j{"j", c_index_type()};
      const exprt formula = and_exprt{
        n_is_3,
        equal_exprt{i, from_integer(7, c_index_type())},
        equal_exprt{j, i},
        notequal_exprt{index_exprt{array_of, i}, index_exprt{array_of, j}}};
      REQUIRE(array_theory_solve(formula, false) == unsat);
    }
  }

  GIVEN("an array_of of constant size 300 and an index of 8 bits")
  {
    const array_of_exprt array_of{
      five, array_typet{u8, from_integer(300, size_type())}};
    const symbol_exprt k{"k", u8};

    THEN("the index is not compared with the size truncated to 8 bits")
    {
      const exprt formula = and_exprt{
        equal_exprt{k, from_integer(200, u8)},
        notequal_exprt{index_exprt{array_of, k}, five}};
      REQUIRE(array_theory_solve(formula, true) == unsat);
    }
  }

  GIVEN("an array_of of infinite size")
  {
    const array_of_exprt array_of{
      five, array_typet{u8, infinity_exprt{size_type()}}};

    THEN("all its elements are its value")
    {
      const exprt formula = and_exprt{
        equal_exprt{i, from_integer(1000, c_index_type())},
        notequal_exprt{index_exprt{array_of, i}, five}};
      REQUIRE(array_theory_solve(formula, false) == unsat);
    }
  }
}
