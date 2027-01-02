/*******************************************************************\

Module: Inductiveness

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Inductiveness

#ifndef CPROVER_CPROVER_INDUCTIVENESS_H
#define CPROVER_CPROVER_INDUCTIVENESS_H

#include "solver_types.h"

class solver_optionst;

class inductiveness_resultt
{
public:
  enum outcomet
  {
    INDUCTIVE,
    BASE_CASE_FAIL,
    STEP_CASE_FAIL
  } outcome;

  static inductiveness_resultt inductive()
  {
    return inductiveness_resultt(INDUCTIVE);
  }

  static inductiveness_resultt base_case_fail(workt refuted)
  {
    auto result = inductiveness_resultt(BASE_CASE_FAIL);
    result.work = std::move(refuted);
    return result;
  }

  static inductiveness_resultt step_case_fail(workt dropped)
  {
    auto result = inductiveness_resultt(STEP_CASE_FAIL);
    result.work = std::move(dropped);
    return result;
  }

  std::optional<workt> work;

private:
  explicit inductiveness_resultt(outcomet __outcome) : outcome(__outcome)
  {
  }
};

/// Checks whether the invariants in \p frames are inductive, by propagating
/// them backwards along the implications until saturation.
/// \param frames: the frames, with the candidate invariants
/// \param address_taken: the variables whose address is taken
/// \param solver_options: the options of the solver
/// \param ns: the namespace of the program
/// \param properties: all properties of the program
/// \param property_index: the index of the property in \p properties that is
///   being checked
/// \param search_after_drop: when an obligation is dropped because a path
///   exceeds the loop limit, continue propagating the obligations on the
///   other paths, and report a counterexample if one of them reaches an
///   initial state. Otherwise, return as soon as an obligation is dropped.
/// \return INDUCTIVE, BASE_CASE_FAIL with the obligation that is violated in
///   an initial state, or STEP_CASE_FAIL with the first dropped obligation
inductiveness_resultt inductiveness_check(
  std::vector<framet> &frames,
  const std::unordered_set<symbol_exprt, irep_hash> &address_taken,
  const solver_optionst &solver_options,
  const namespacet &ns,
  std::vector<propertyt> &properties,
  std::size_t property_index,
  bool search_after_drop);

#endif // CPROVER_CPROVER_INDUCTIVENESS_H
