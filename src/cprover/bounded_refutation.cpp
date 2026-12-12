/*******************************************************************\

Module: Bounded Refutation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Bounded Refutation

#include "bounded_refutation.h"

#include "counterexample_found.h"
#include "propagate.h"

#include <algorithm>
#include <deque>

using disjunct_sett = std::unordered_set<exprt, irep_hash>;

/// \return the disjuncts of \p src, with nested disjunctions flattened
static disjunct_sett disjuncts(const exprt &src)
{
  disjunct_sett result;
  std::vector<const exprt *> stack = {&src};
  while(!stack.empty())
  {
    const exprt &e = *stack.back();
    stack.pop_back();
    if(e.id() == ID_or)
    {
      for(const auto &op : e.operands())
        stack.push_back(&op);
    }
    else
      result.insert(e);
  }
  return result;
}

/// \return true if every element of \p a is in \p b
static bool is_subset(const disjunct_sett &a, const disjunct_sett &b)
{
  if(a.size() > b.size())
    return false;
  return std::all_of(
    a.begin(), a.end(), [&b](const exprt &e) { return b.count(e) != 0; });
}

/// \return the number of nodes of the expression tree \p src, counted
///   without sharing, or \p limit + 1 if that number exceeds \p limit;
///   the cost is bounded by \p limit
static std::size_t bounded_size(const exprt &src, std::size_t limit)
{
  std::size_t count = 0;
  std::vector<const exprt *> stack = {&src};
  while(!stack.empty())
  {
    const exprt &e = *stack.back();
    stack.pop_back();
    if(++count > limit)
      break;
    for(const auto &op : e.operands())
      stack.push_back(&op);
  }
  return count;
}

std::optional<propertyt::tracet> bounded_refutation(
  const std::vector<framet> &frames,
  const std::unordered_set<symbol_exprt, irep_hash> &address_taken,
  const solver_optionst &solver_options,
  const namespacet &ns,
  const propertyt &property)
{
  const auto frame_map = build_frame_map(frames);

  // The obligations enqueued so far, per frame, as sets of disjuncts.
  // A new obligation whose disjuncts include all disjuncts of an earlier
  // obligation in the same frame is implied by that earlier obligation.
  // Any state that violates the new obligation therefore also violates the
  // earlier one, and the search for the earlier one finds the same
  // counterexamples, with a path that is not longer. Hence, the new
  // obligation can be ignored.
  std::vector<std::vector<disjunct_sett>> seen(frames.size());
  const std::size_t max_comparisons = 64;

  // The cost of propagating an obligation grows with its size, and
  // obligations may grow quickly when unrolling loops. We limit the size of
  // each obligation, and the total size of all obligations.
  const std::size_t max_obligation_size = 5000;
  std::size_t total_size_budget = 1000000;

  std::deque<workt> queue;
  std::size_t enqueued = 0;

  const auto enqueue = [&](workt work)
  {
    if(work.invariant == true)
      return; // cannot fail
    if(enqueued >= solver_options.refutation_limit)
      return; // out of budget
    const auto size = bounded_size(work.invariant, max_obligation_size);
    if(size > max_obligation_size || size > total_size_budget)
      return; // too large
    auto new_disjuncts = disjuncts(work.invariant);
    auto &seen_in_frame = seen[work.frame.index];
    // Compare with the most recent ones only, to bound the cost.
    const std::size_t first = seen_in_frame.size() > max_comparisons
                                ? seen_in_frame.size() - max_comparisons
                                : 0;
    for(std::size_t i = first; i < seen_in_frame.size(); i++)
    {
      if(is_subset(seen_in_frame[i], new_disjuncts))
        return; // implied by an earlier obligation
    }
    seen_in_frame.push_back(std::move(new_disjuncts));
    enqueued++;
    total_size_budget -= size;
    queue.push_back(std::move(work));
  };

  enqueue(workt(property.frame, property.condition, {property.frame}));

  const auto propagator =
    [&](const symbol_exprt &symbol, exprt obligation, const workt::patht &path)
  {
    const auto frame_ref = find_frame(frame_map, symbol);
    auto new_path = path;
    new_path.push_back(frame_ref);
    enqueue(workt(frame_ref, std::move(obligation), std::move(new_path)));
  };

  while(!queue.empty())
  {
    const auto work = std::move(queue.front());
    queue.pop_front();

    auto trace = counterexample_found(
      frames, work, address_taken, solver_options.verbose, ns);

    if(trace.has_value())
      return trace;

    propagate(
      frames, work, address_taken, solver_options.verbose, ns, propagator);
  }

  return {};
}
