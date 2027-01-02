/*******************************************************************\

Module: Bounded Refutation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Bounded Refutation

#ifndef CPROVER_CPROVER_BOUNDED_REFUTATION_H
#define CPROVER_CPROVER_BOUNDED_REFUTATION_H

#include "solver.h"
#include "solver_types.h"

#include <optional>

/// Searches for a counterexample to a property by propagating the property
/// backwards without any generalization, checking for each obligation whether
/// it fails in an initial state.
///
/// The obligations are weakest preconditions of the property along a path,
/// i.e., an obligation that fails in an initial state yields a real
/// counterexample, whose trace is built by \ref counterexample_found. In
/// contrast to the inductiveness check, obligations are not dropped when
/// their path revisits a frame, and obligations are not merged with the
/// candidate invariant, which permits finding counterexamples that need many
/// loop iterations.
///
/// The search is breadth-first, i.e., it finds a counterexample with a
/// shortest path. An obligation is skipped when its disjuncts include all
/// disjuncts of one of the recent obligations in the same frame, as it is
/// then implied by that one. The cost is bounded: at most
/// \p solver_options.refutation_limit obligations are examined, and there
/// are fixed limits on the size of each obligation and on the total size of
/// all obligations.
/// \param frames: the frames
/// \param address_taken: symbols that have their address taken
/// \param solver_options: provides the effort limit
/// \param ns: namespace
/// \param property: the property to refute
/// \return a trace if a counterexample was found
std::optional<propertyt::tracet> bounded_refutation(
  const std::vector<framet> &frames,
  const std::unordered_set<symbol_exprt, irep_hash> &address_taken,
  const solver_optionst &solver_options,
  const namespacet &ns,
  const propertyt &property);

#endif // CPROVER_CPROVER_BOUNDED_REFUTATION_H
