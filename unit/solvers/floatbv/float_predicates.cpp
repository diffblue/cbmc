/*******************************************************************\

Module: Unit tests for floating-point classification predicates

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for the `isfinite` encodings of float_utilst, float_bvt and
/// boolbvt

#include <util/bitvector_types.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/std_expr.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/floatbv/float_bv.h>
#include <solvers/floatbv/float_utils.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#include <vector>

static const std::vector<ieee_float_spect> &specs()
{
  static const std::vector<ieee_float_spect> result{
    ieee_float_spect::half_precision(),
    ieee_float_spect::single_precision(),
    ieee_float_spect::double_precision(),
    ieee_float_spect::x86_80(),
    ieee_float_spect::quadruple_precision()};
  return result;
}

SCENARIO(
  "float_utilst::is_finite agrees with is_infinity and is_NaN",
  "[core][solvers][floatbv][float_utils]")
{
  for(const auto &spec : specs())
  {
    satcheckt satcheck{null_message_handler};
    float_utilst float_utils{satcheck, spec.to_type()};
    const bvt x = satcheck.new_variables(spec.width());

    const literalt finite = float_utils.is_finite(x);
    const literalt reference =
      !satcheck.lor(float_utils.is_infinity(x), float_utils.is_NaN(x));
    satcheck.l_set_to_true(satcheck.lxor(finite, reference));

    INFO("width " << spec.width());
    REQUIRE(satcheck.prop_solve() == propt::resultt::P_UNSATISFIABLE);
  }
}

SCENARIO(
  "float_bvt::isfinite agrees with isinf and isnan",
  "[core][solvers][floatbv][float_bv]")
{
  for(const auto &spec : specs())
  {
    satcheckt satcheck{null_message_handler};
    boolbvt boolbv{empty_namespace, satcheck, null_message_handler};
    const symbol_exprt x{"x", bv_typet{spec.width()}};

    const exprt finite = float_bvt::isfinite(x, spec);
    const exprt reference =
      not_exprt{or_exprt{float_bvt::isinf(x, spec), float_bvt::isnan(x, spec)}};
    boolbv << notequal_exprt{finite, reference};

    INFO("width " << spec.width());
    REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
  }
}

SCENARIO("boolbvt converts isfinite_exprt", "[core][solvers][flattening]")
{
  GIVEN("A floating-point operand")
  {
    for(const auto &spec : specs())
    {
      satcheckt satcheck{null_message_handler};
      boolbvt boolbv{empty_namespace, satcheck, null_message_handler};
      const symbol_exprt x{"x", spec.to_type()};

      const exprt reference =
        not_exprt{or_exprt{isinf_exprt{x}, isnan_exprt{x}}};
      boolbv << notequal_exprt{isfinite_exprt{x}, reference};

      INFO("width " << spec.width());
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }

  GIVEN("A fixed-point operand")
  {
    satcheckt satcheck{null_message_handler};
    boolbvt boolbv{empty_namespace, satcheck, null_message_handler};
    fixedbv_typet fixedbv_type;
    fixedbv_type.set_width(32);
    fixedbv_type.set_integer_bits(16);
    const symbol_exprt x{"x", fixedbv_type};

    THEN("it is always finite")
    {
      boolbv << not_exprt{isfinite_exprt{x}};
      REQUIRE(boolbv() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}
