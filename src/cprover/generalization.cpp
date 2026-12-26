/*******************************************************************\

Module: Generalization

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Generalization

#include "generalization.h"

#include <util/arith_tools.h>
#include <util/console.h>
#include <util/format_expr.h>

#include "solver.h"
#include "state.h"

#include <algorithm>
#include <iostream>
#include <map>

class frequency_mapt
{
public:
  explicit frequency_mapt(const exprt &expr)
  {
    setup_rec(expr);
  }

  void operator()(const exprt &expr)
  {
    count_rec(expr);
  }

  using counterst = std::map<exprt, std::size_t>;

  // return frequencies, highest to lowest
  std::vector<counterst::const_iterator> frequencies() const
  {
    std::vector<counterst::const_iterator> result;
    for(auto it = counters.begin(); it != counters.end(); it++)
      result.push_back(it);
    std::sort(
      result.begin(),
      result.end(),
      [](counterst::const_iterator a, counterst::const_iterator b) -> bool {
        return a->second > b->second;
      });
    return result;
  }

protected:
  counterst counters;

  void count_rec(const exprt &expr)
  {
    if(expr.id() == ID_or)
    {
      for(auto &op : expr.operands())
        count_rec(op);
    }
    else
    {
      auto it = counters.find(expr);
      if(it != counters.end())
        it->second++;
    }
  }

  void setup_rec(const exprt &expr)
  {
    if(expr.id() == ID_or)
    {
      for(auto &op : expr.operands())
        setup_rec(op);
    }
    else
      counters.emplace(expr, 0);
  }
};

/// Does \p src have the form r_ok(ς, p, 1)?
static bool has_string_invariant_candidate(const exprt &condition)
{
  if(condition.id() != ID_state_r_ok)
    return false;

  const auto size =
    numeric_cast<mp_integer>(to_state_ok_expr(condition).size());
  return size.has_value() && *size == 1;
}

/// Collect the pointers p in disjuncts of \p src of the form r_ok(ς, p, 1)
/// or is_cstring(ς, p).
static void string_candidates(const exprt &src, std::vector<exprt> &candidates)
{
  if(src.id() == ID_or)
  {
    for(const auto &op : src.operands())
      string_candidates(op, candidates);
  }
  else if(has_string_invariant_candidate(src))
  {
    const auto &ok_expr = to_state_ok_expr(src);
    candidates.push_back(
      state_is_cstring_exprt(ok_expr.state(), ok_expr.address()));
  }
  else if(src.id() == ID_state_is_cstring)
    candidates.push_back(src);
}

bool generalization(
  std::vector<framet> &frames,
  const workt &dropped,
  const propertyt &property,
  const solver_optionst &solver_options,
  bool string_invariants)
{
  // Look at the frame where we've given up
  auto &frame = frames[dropped.frame.index];

  std::vector<exprt> candidates;

  for(const auto &invariant : frame.invariants)
    string_candidates(invariant, candidates);

  // If the frame has no such invariant, take the first obligation, which is
  // the one closest to the property.  The later ones are unrollings of the
  // loop and talk about p+1, p+2, etc.
  if(candidates.empty() && !frame.obligations.empty())
    string_candidates(frame.obligations.front(), candidates);

  const bool have_candidates = !candidates.empty();

  if(string_invariants && have_candidates)
  {
    for(auto &candidate : candidates)
    {
      if(solver_options.verbose)
        std::cout << consolet::yellow << "NI " << format(candidate)
                  << consolet::reset << '\n';
      frame.add_invariant(std::move(candidate));
    }

    return true;
  }

  // We generalize by dropping disjuncts.
  // Look at the frequencies of the disjuncts in the proof obligation
  // among the candidate invariant and the previous obligations.
  frequency_mapt frequency_map(dropped.invariant);

  for(auto &i : frame.invariants)
    frequency_map(i);

  for(auto &o : frame.obligations)
    frequency_map(o);

  const auto frequencies = frequency_map.frequencies();

  if(solver_options.verbose)
  {
    for(auto entry : frequencies)
    {
      std::cout << "Freq " << entry->second << " " << format(entry->first)
                << "\n";
    }
  }

  // form disjunction of top ones
  exprt::operandst disjuncts;
  for(auto entry : frequencies)
  {
    if(entry->second == frequencies.front()->second)
      disjuncts.push_back(entry->first);
  }

  // Does this actually strengthen the formula?
  if(disjuncts.size() < frequencies.size())
  {
    auto new_invariant = disjunction(disjuncts);
    frame.add_invariant(new_invariant);
    if(solver_options.verbose)
      std::cout << consolet::yellow << "NI " << format(new_invariant)
                << consolet::reset << '\n';
  }
  else
  {
    // no, give up
  }

  return have_candidates;
}
