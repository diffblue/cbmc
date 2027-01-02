/*******************************************************************\

Module: State-encoding solver backend selection

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Construction of the decision procedure used for cprover's state-encoding
/// queries.

#include "state_encoding_solver_factory.h"

#include <util/get_base_name.h>
#include <util/suffix.h>

#include <solvers/sat/satcheck.h>

#include "bv_pointers_wide.h"
#include "cprover_smt2_dec.h"

/// \param binary: an SMT2 solver binary, possibly with a directory
/// \return the solver family whose command line and SMT-LIB2 features to use
///   for \p binary, derived from the name of the binary
static smt2_dect::solvert smt2_solver_family(const std::string &binary)
{
  std::string name = get_base_name(binary, false);
  if(has_suffix(name, ".exe"))
    name.resize(name.size() - 4);

  if(name == "z3")
    return smt2_dect::solvert::Z3;
  else if(name == "cvc5")
    return smt2_dect::solvert::CVC5;
  else if(name == "bitwuzla")
    return smt2_dect::solvert::BITWUZLA;
  else
    return smt2_dect::solvert::GENERIC;
}

state_encoding_solvert make_state_encoding_solver(
  const namespacet &ns,
  const std::string &smt2_solver_binary,
  message_handlert &message_handler)
{
  state_encoding_solvert result;

  if(smt2_solver_binary.empty())
  {
    result.sat = std::make_unique<satcheckt>(message_handler);
    result.solver =
      std::make_unique<bv_pointers_widet>(ns, *result.sat, message_handler);
  }
  else
  {
    result.solver = std::make_unique<cprover_smt2_dect>(
      ns,
      smt2_solver_family(smt2_solver_binary),
      smt2_solver_binary,
      message_handler);
    result.external_smt2 = true;
  }

  return result;
}
