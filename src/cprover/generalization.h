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

/// Try to weaken the candidate invariant of the frame the given obligation
/// was dropped in, by dropping disjuncts from it.
/// \param frames: the frames, the relevant one of which is updated
/// \param dropped: the obligation the solver gave up on
/// \return true if a new candidate invariant was added, and false when there
///   is nothing weaker left to try, in which case repeating the inductiveness
///   check would repeat its outcome
bool generalization(
  std::vector<framet> &frames,
  const workt &dropped,
  const propertyt &,
  const solver_optionst &);

#endif // CPROVER_CPROVER_GENERALIZATION_H
