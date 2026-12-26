/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_SMT2_SMT2_DEC_H
#define CPROVER_SOLVERS_SMT2_SMT2_DEC_H

#include <util/threeval.h>

#include "smt2_conv.h"

class message_handlert;

class smt2_stringstreamt
{
protected:
  std::stringstream stringstream;
};

/*! \brief Decision procedure interface for various SMT 2.x solvers
*/
class smt2_dect : protected smt2_stringstreamt, public smt2_convt
{
public:
  smt2_dect(
    const namespacet &_ns,
    const std::string &_benchmark,
    const std::string &_notes,
    const std::string &_logic,
    solvert _solver,
    const std::string &_solver_binary_or_empty,
    message_handlert &_message_handler)
    : smt2_convt(_ns, _benchmark, _notes, _logic, _solver, stringstream),
      solver_binary_or_empty(_solver_binary_or_empty),
      message_handler(_message_handler)
  {
  }

  std::string decision_procedure_text() const override;

  /// Print the values of the Boolean variables as read from the solver's
  /// most recent satisfying assignment.
  void print_assignment(std::ostream &) const override;

  /// Return the value of \p expr in the solver's most recent satisfying
  /// assignment, or nil if not available. Symbols that have never been
  /// converted are returned unchanged.
  exprt get(const exprt &expr) const override;

protected:
  std::string solver_binary_or_empty;
  message_handlert &message_handler;
  resultt dec_solve(const exprt &) override;

  /// Everything except the footer is cached, so that output files can be
  /// rewritten with varying footers.
  std::stringstream cached_output;

  /// Parse the solver's response from \p in and, if it is satisfiable, store
  /// the satisfying assignment in `boolean_assignment` and `value_map`.
  resultt read_result(std::istream &in);

  /// The values of the Boolean variables B0, B1, ... in the solver's most
  /// recent satisfying assignment, as filled in by `read_result`.
  std::vector<bool> boolean_assignment;

  /// Look up the value of \p l in `boolean_assignment`.
  tvt l_get(literalt l) const;

  typedef std::unordered_map<irep_idt, exprt> value_mapt;
  /// Maps the identifiers in `identifier_map` to the values parsed from the
  /// solver's get-value output by `read_result`.
  value_mapt value_map;
};

#endif // CPROVER_SOLVERS_SMT2_SMT2_DEC_H
