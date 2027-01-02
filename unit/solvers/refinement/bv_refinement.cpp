/*******************************************************************\

Module: Unit tests for bv_refinementt

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for bv_refinementt

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/message.h>
#include <util/std_expr.h>

#include <solvers/refinement/bv_refinement.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

SCENARIO(
  "bv_refinementt refines the array decision procedure",
  "[core][solvers][refinement][bv_refinementt]")
{
  null_message_handlert message_handler;

  GIVEN("A two-dimensional array that the array decision procedure handles")
  {
    satcheckt satcheck{message_handler};

    bv_refinementt::infot info;
    info.ns = &empty_namespace;
    info.prop = &satcheck;
    info.message_handler = &message_handler;
    info.refine_arrays = true;
    info.refine_arithmetic = false;
    bv_refinementt solver{info};
    solver.unbounded_array = boolbvt::unbounded_arrayt::U_ALL;

    // a is an array of 1000 arrays of 2 32-bit integers
    const unsignedbv_typet u32{32};
    const std::size_t width = 1000 * 2 * u32.get_width();
    const array_typet inner_type{u32, from_integer(2, u32)};
    const symbol_exprt a{"a", array_typet{inner_type, from_integer(1000, u32)}};
    const symbol_exprt i{"i", u32};
    const symbol_exprt j{"j", u32};
    const exprt zero = from_integer(0, u32);
    const exprt five = from_integer(5, u32);

    // a[i][0] = 5 and i = j imply a[j][0] = 5 by the Ackermann constraint
    // i = j => a[i] = a[j], which the refinement loop adds lazily, and the
    // element-wise constraints of the equality a[i] = a[j]
    solver.set_to_true(equal_exprt{index_exprt{index_exprt{a, i}, zero}, five});
    solver.set_to_true(equal_exprt{i, j});
    solver.set_to_true(
      notequal_exprt{index_exprt{index_exprt{a, j}, zero}, five});

    THEN("The formula is unsatisfiable, and a is not converted to bits")
    {
      REQUIRE(solver() == decision_proceduret::resultt::D_UNSATISFIABLE);

      // Freezing the symbols of the lazy constraints must not convert a,
      // which would add as many variables as a has bits.
      REQUIRE(satcheck.no_variables() < width);
    }
  }
}
