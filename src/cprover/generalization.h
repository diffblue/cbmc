/*******************************************************************\

Module: Generalization

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Generalization

#ifndef CPROVER_CPROVER_GENERALIZATION_H
#define CPROVER_CPROVER_GENERALIZATION_H

#include "solver_types.h" // IWYU pragma: keep

class solver_optionst;

/// Generalize the invariants of the frame where the solver gave up.
/// \param frames: the frames, whose invariants are generalized
/// \param dropped: the obligation that the solver gave up on
/// \param property: the property that is being checked
/// \param solver_options: the options of the solver
/// \param string_invariants: Instead of dropping disjuncts, propose
///   is_cstring(ς, p) as invariant when the frame has an obligation or
///   invariant r_ok(ς, p, 1) or is_cstring(ς, p).  A loop that scans a
///   C string maintains this invariant, but dropping disjuncts does not
///   find it.  The candidate is checked for inductiveness like any other.
/// \return true iff there is such a candidate
bool generalization(
  std::vector<framet> &frames,
  const workt &dropped,
  const propertyt &property,
  const solver_optionst &solver_options,
  bool string_invariants);

#endif // CPROVER_CPROVER_GENERALIZATION_H
