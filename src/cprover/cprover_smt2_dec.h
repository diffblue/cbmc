/*******************************************************************\

Module: SMT2 decision procedure for cprover state encoding

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// An external SMT2 solver as decision procedure for cprover's
/// state-encoding queries.

#ifndef CPROVER_CPROVER_CPROVER_SMT2_DEC_H
#define CPROVER_CPROVER_CPROVER_SMT2_DEC_H

#include <solvers/smt2/smt2_dec.h>

#include <string>

class message_handlert;
class namespacet;

/// SMT2 decision procedure configured for cprover's state encoding.
///
/// The SMT-LIB2 features (datatypes, `as const`, ...) are those that
/// \ref smt2_convt enables for the given solver family.
///
/// \ref smt2_convt declares object, field and element addresses as
/// uninterpreted functions, so distinct objects could share an address and an
/// object's address could be null. This class instead encodes them like
/// \ref bv_pointers_widet does: an object address is the object's number in
/// \ref pointer_logict with offset zero, and field and element addresses add
/// the field or element offset to the offset of the base address.
class cprover_smt2_dect : public smt2_dect
{
public:
  /// \param _ns: namespace for the types of the queries
  /// \param _solver: the solver family, which determines the SMT-LIB2
  ///   features used and the command line
  /// \param _solver_binary_or_empty: the solver binary to run, or empty to run
  ///   the default binary of \p _solver
  /// \param _message_handler: receives the solver's error messages
  cprover_smt2_dect(
    const namespacet &_ns,
    solvert _solver,
    const std::string &_solver_binary_or_empty,
    message_handlert &_message_handler);

protected:
  /// Register the converters that encode object, field and element addresses
  /// as described in the class documentation.
  void add_address_converters();
};

#endif // CPROVER_CPROVER_CPROVER_SMT2_DEC_H
