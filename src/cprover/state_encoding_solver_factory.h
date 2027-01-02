/*******************************************************************\

Module: State-encoding solver backend selection

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Construction of the decision procedure used for cprover's state-encoding
/// queries: either the built-in SAT backend (bit-vector flattening) or an
/// external SMT2 solver.

#ifndef CPROVER_CPROVER_STATE_ENCODING_SOLVER_FACTORY_H
#define CPROVER_CPROVER_STATE_ENCODING_SOLVER_FACTORY_H

#include <solvers/decision_procedure.h>
#include <solvers/prop/prop.h>

#include <memory>
#include <string>

class message_handlert;
class namespacet;

/// The decision procedure for one state-encoding query, together with the
/// objects it depends on.
struct state_encoding_solvert
{
  /// The SAT solver behind `solver`; only set for the SAT backend. Declared
  /// first so that it outlives `solver`.
  std::unique_ptr<propt> sat;
  /// The decision procedure to drive the query with.
  std::unique_ptr<decision_proceduret> solver;
  /// True if `solver` is an external SMT2 solver, false for the SAT backend.
  bool external_smt2 = false;
};

/// Construct the state-encoding solver backend.
/// \param ns: namespace for the types of the queries
/// \param smt2_solver_binary: the external SMT2 solver to run, or empty to use
///   the built-in SAT backend. The solver family (Z3, CVC5, Bitwuzla, or
///   generic SMT-LIB2) is derived from the name of the binary.
/// \param message_handler: receives the solver's messages
/// \return the decision procedure and the objects it depends on
state_encoding_solvert make_state_encoding_solver(
  const namespacet &ns,
  const std::string &smt2_solver_binary,
  message_handlert &message_handler);

#endif // CPROVER_CPROVER_STATE_ENCODING_SOLVER_FACTORY_H
