/*******************************************************************\

Module: Unit tests for satcheck_minisat2

Author: Peter Schrammel

\*******************************************************************/

/// \file
/// Unit tests for satcheck_minisat2

#if defined(HAVE_MINISAT2) || defined(HAVE_MERGESAT)

#  include <testing-utils/use_catch.h>

#  include <solvers/prop/literal.h>
#  include <solvers/sat/satcheck_minisat2.h>
#  include <util/cout_message.h>

SCENARIO("satcheck_minisat2", "[core][solvers][sat][satcheck_minisat2]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  GIVEN("A satisfiable formula f")
  {
    satcheck_minisat_no_simplifiert satcheck(message_handler);
    literalt f = satcheck.new_variable();
    satcheck.l_set_to_true(f);

    THEN("is indeed satisfiable")
    {
      REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
    }
    THEN("is unsatisfiable under a false assumption")
    {
      bvt assumptions;
      assumptions.push_back(const_literal(false));
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_UNSATISFIABLE);
    }
  }

  GIVEN("An unsatisfiable formula f && !f")
  {
    satcheck_minisat_no_simplifiert satcheck(message_handler);
    literalt f = satcheck.new_variable();
    satcheck.l_set_to_true(satcheck.land(f, !f));

    THEN("is indeed unsatisfiable")
    {
      REQUIRE(satcheck.prop_solve() == propt::resultt::P_UNSATISFIABLE);
    }
  }

  GIVEN("An unsatisfiable formula false implied by a")
  {
    satcheck_minisat_no_simplifiert satcheck(message_handler);
    literalt a = satcheck.new_variable();
    literalt a_implies_false = satcheck.lor(!a, const_literal(false));
    satcheck.l_set_to_true(a_implies_false);

    THEN("is indeed unsatisfiable under assumption a")
    {
      bvt assumptions;
      assumptions.push_back(a);
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_UNSATISFIABLE);
    }
    THEN("is still unsatisfiable under assumption a and true")
    {
      bvt assumptions;
      assumptions.push_back(const_literal(true));
      assumptions.push_back(a);
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_UNSATISFIABLE);
    }
    THEN("becomes satisfiable when assumption a is lifted")
    {
      bvt assumptions;
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_SATISFIABLE);
    }
  }
}

TEMPLATE_TEST_CASE(
  "satcheck_minisat2 incremental solving",
  "[core][solvers][sat][satcheck_minisat2]",
  satcheck_minisat_no_simplifiert,
  satcheck_minisat_simplifiert)
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  // Solve the same formula repeatedly with and without an assumption that
  // makes it unsatisfiable: an unsatisfiable result under assumptions must not
  // persist into the next call.
  TestType satcheck(message_handler);
  literalt a = satcheck.new_variable();
  literalt b = satcheck.new_variable();
  satcheck.l_set_to_true(satcheck.lor(!a, const_literal(false)));
  satcheck.l_set_to_true(satcheck.lor(a, b));
  satcheck.set_frozen(a);
  satcheck.set_frozen(b);

  const bvt assume_a{a};
  REQUIRE(satcheck.prop_solve(assume_a) == propt::resultt::P_UNSATISFIABLE);
  REQUIRE(satcheck.prop_solve(bvt{}) == propt::resultt::P_SATISFIABLE);
  REQUIRE(satcheck.l_get(b) == tvt{true});
  REQUIRE(satcheck.prop_solve(assume_a) == propt::resultt::P_UNSATISFIABLE);
  REQUIRE(satcheck.prop_solve(bvt{}) == propt::resultt::P_SATISFIABLE);
}

#endif
