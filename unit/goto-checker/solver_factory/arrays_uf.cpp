/*******************************************************************\

Module: Unit tests for solver_factoryt

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for the handling of the option arrays-uf by solver_factoryt

#include <util/message.h>
#include <util/options.h>

#include <goto-checker/solver_factory.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

TEST_CASE(
  "solver_factoryt applies arrays-uf to the bit-vector decision procedures",
  "[core][goto-checker][solver_factory]")
{
  null_message_handlert message_handler;

  // the options that select the default, bit-vector refinement and string
  // refinement decision procedures, respectively
  const std::string solver_option =
    GENERATE(as<std::string>{}, "", "refine", "refine-strings");

  const auto arrays_uf = GENERATE(
    std::make_pair("auto", boolbvt::unbounded_arrayt::U_NONE),
    std::make_pair("never", boolbvt::unbounded_arrayt::U_NONE),
    std::make_pair("always", boolbvt::unbounded_arrayt::U_ALL));

  optionst options;
  if(!solver_option.empty())
    options.set_option(solver_option, true);
  options.set_option("arrays-uf", arrays_uf.first);

  solver_factoryt factory{options, empty_namespace, message_handler, false};
  const auto solver = factory.get_solver();

  INFO("solver option: '" << solver_option << "'");
  INFO("arrays-uf: " << arrays_uf.first);
  REQUIRE(
    solver->boolbv_decision_procedure().unbounded_array == arrays_uf.second);
}
