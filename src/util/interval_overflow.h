/*******************************************************************\

Module: Overflow predicates over integer intervals

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Evaluation of the overflow predicates (\ref binary_overflow_exprt and
/// \ref unary_minus_overflow_exprt) over integer intervals, for use by
/// abstract domains.

#ifndef CPROVER_UTIL_INTERVAL_OVERFLOW_H
#define CPROVER_UTIL_INTERVAL_OVERFLOW_H

#include "integer_interval.h"
#include "irep.h"
#include "threeval.h"

class typet;

/// Evaluate the binary overflow predicate \p overflow_id (the id of a
/// \ref binary_overflow_exprt) for all values of \p lhs and \p rhs.
/// \param overflow_id: the id of the predicate, e.g., `ID_overflow_plus`
/// \param lhs_type: the type of the left-hand operand
/// \param lhs: the values of the left-hand operand; unset bounds stand for
///   the bounds of \p lhs_type
/// \param rhs_type: the type of the right-hand operand
/// \param rhs: the values of the right-hand operand; unset bounds stand for
///   the bounds of \p rhs_type
/// \return True if the operation overflows for all these values, false if it
///   overflows for none, and unknown otherwise, or if the predicate or the
///   operand types are not supported
tvt evaluate_binary_overflow(
  const irep_idt &overflow_id,
  const typet &lhs_type,
  const integer_intervalt &lhs,
  const typet &rhs_type,
  const integer_intervalt &rhs);

/// Evaluate \ref unary_minus_overflow_exprt for all values of \p op.
/// \param type: the type of the operand
/// \param op: the values of the operand; unset bounds stand for the bounds of
///   \p type
/// \return True if negation overflows for all these values, false if it
///   overflows for none, and unknown otherwise, or if \p type is not
///   supported
tvt evaluate_unary_minus_overflow(
  const typet &type,
  const integer_intervalt &op);

#endif // CPROVER_UTIL_INTERVAL_OVERFLOW_H
