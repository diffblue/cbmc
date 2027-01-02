/*******************************************************************\

Module: k-induction

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// k-induction

#include "k_induction.h"

#include <util/message.h>
#include <util/std_expr.h>

#include <goto-programs/remove_skip.h>

#include <analyses/local_may_alias.h>
#include <analyses/natural_loops.h>

#include "havoc_utils.h"
#include "loop_utils.h"
#include "unwind.h"

#include <algorithm>
#include <optional>
#include <set>
#include <vector>

class k_inductiont
{
public:
  k_inductiont(
    const irep_idt &_function_id,
    goto_functiont &_goto_function,
    bool _base_case,
    bool _step_case,
    unsigned _k,
    const namespacet &ns,
    message_handlert &message_handler)
    : function_id(_function_id),
      goto_function(_goto_function),
      local_may_alias(_goto_function),
      natural_loops(_goto_function.body),
      base_case(_base_case),
      step_case(_step_case),
      k(_k),
      ns(ns),
      log(message_handler)
  {
    k_induction();
  }

protected:
  const irep_idt &function_id;
  goto_functiont &goto_function;
  local_may_aliast local_may_alias;
  natural_loops_mutablet natural_loops;

  const bool base_case, step_case;
  const unsigned k;

  const namespacet &ns;

  messaget log;

  /// An outermost loop to be instrumented, with the facts that are computed
  /// before any loop of the function is changed.
  struct loop_infot
  {
    goto_programt::targett head;
    const loopt *loop;
    goto_programt::targett exit;
    /// The highest location number of an instruction that belongs to a nested
    /// loop, or no value if the loop contains no nested loop.
    std::optional<unsigned> nested_loops_end;
  };

  void k_induction();

  static exprt exit_condition(
    goto_programt::const_targett loop_head,
    goto_programt::const_targett loop_exit);

  void process_loop(const loop_infot &);
};

/// Compute the condition under which the loop exits right at the start of an
/// iteration. process_loop assumes it on the path that falls through after the
/// last unwound copy of the loop body, which is the start of a further
/// iteration. The loop exits there exactly if the loop head is a goto to the
/// loop exit whose condition holds, as in a `while` loop. With any other loop
/// head, for example in a `do while` loop or in some loops formed with `goto`,
/// the loop continues, and the result is `false`, which removes that path.
/// The condition of a backedge does not help here: on that path, either the
/// backedge was taken, so its condition held, or another jump to the loop head
/// was taken, which says nothing about that condition.
/// \param loop_head: the head of the loop
/// \param loop_exit: the first instruction after the loop
/// \return the condition under which the loop exits at its head
exprt k_inductiont::exit_condition(
  const goto_programt::const_targett loop_head,
  const goto_programt::const_targett loop_exit)
{
  if(loop_head->is_goto() && loop_head->get_target() == loop_exit)
    return loop_head->condition();

  return false_exprt{};
}

void k_inductiont::process_loop(const loop_infot &info)
{
  const goto_programt::targett loop_head = info.head;
  const goto_programt::targett loop_exit = info.exit;

  // This is assumed only on the path that falls through after the last copy of
  // the loop body. Jumps to the loop exit, such as the exit at the loop head of
  // each copy or a `break`, do not pass through it.
  const exprt exit_cond = exit_condition(loop_head, loop_exit);

  if(base_case)
  {
    // now unwind k times
    std::vector<goto_programt::targett> iteration_points;

    goto_unwindt goto_unwind;
    goto_unwind.unwind(
      function_id,
      goto_function.body,
      loop_head,
      loop_exit,
      k,
      goto_unwindt::unwind_strategyt::PARTIAL,
      iteration_points);

    // assume that the loop exits instead of starting iteration k+1
    goto_function.body.insert_after(
      iteration_points.back(),
      goto_programt::make_assumption(exit_cond, loop_head->source_location()));
  }

  if(step_case)
  {
    // step case

    // find out what can get changed in the loop
    assignst assigns;
    get_assigns(local_may_alias, *info.loop, assigns);

    // build the havocking code
    goto_programt havoc_code;
    havoc_utilst havoc_gen(assigns, ns);
    havoc_gen.append_full_havoc_code(loop_head->source_location(), havoc_code);

    // unwind to get k+1 copies
    std::vector<goto_programt::targett> iteration_points;

    goto_unwindt goto_unwind;
    goto_unwind.unwind(
      function_id,
      goto_function.body,
      loop_head,
      loop_exit,
      k + 1,
      goto_unwindt::unwind_strategyt::PARTIAL,
      iteration_points);

    DATA_INVARIANT(
      iteration_points.size() == k + 1, "number of iteration points");

    // We can remove everything in the first copy up to its first assertion
    // (all of the first copy if it has none). Only the first copy is affected:
    // the other copies hold the paths that leave the loop, for example via a
    // `break`, which the exit assumption does not describe.
    // Nothing is removed if a nested loop extends to the first assertion or
    // beyond: removing a part of a nested loop, such as its exit test but not
    // its backedge, can turn it into a loop that never exits.
    goto_programt::targett first_assertion = loop_head;
    while(first_assertion != iteration_points[0] &&
          !first_assertion->is_assert())
    {
      ++first_assertion;
    }

    if(
      first_assertion == iteration_points[0] ||
      !info.nested_loops_end.has_value() ||
      *info.nested_loops_end < first_assertion->location_number)
    {
      for(goto_programt::targett t = loop_head; t != first_assertion; t++)
        t->turn_into_skip();
    }

    // now turn any assertions in iterations 0..k-1 into assumptions
    goto_programt::targett end=iteration_points[k-1];

    for(goto_programt::targett t=loop_head; t!=end; t++)
    {
      DATA_INVARIANT(
        t != goto_function.body.instructions.end(), "t is in range");
      if(t->is_assert())
        t->turn_into_assume();
    }

    // assume that the loop exits instead of starting iteration k+2
    goto_function.body.insert_after(
      iteration_points.back(),
      goto_programt::make_assumption(exit_cond, loop_head->source_location()));

    // Now havoc at the loop head. Use insert_swap to
    // preserve jumps to loop head.
    goto_function.body.insert_before_swap(loop_head, havoc_code);
  }
}

void k_inductiont::k_induction()
{
  // Only the outermost loops are instrumented. A nested loop is copied with
  // the body of the loop that contains it, but gets no havoc and no exit
  // assumption of its own: each copy is still a loop, which the analysis of
  // the instrumented program has to unwind. This works if cbmc can determine
  // a bound for the nested loop, for example a constant one. Otherwise cbmc
  // needs --unwind, and an insufficient bound shows up as a failed unwinding
  // assertion.
  //
  // A loop is nested if its head belongs to another loop. Classify all loops
  // before changing any of them.
  std::set<goto_programt::targett, goto_programt::target_less_than>
    nested_heads;
  for(const auto &[loop_head, loop] : natural_loops.loop_map)
  {
    for(const auto &t : loop)
    {
      if(t != loop_head && natural_loops.is_loop_header(t))
        nested_heads.insert(t);
    }
  }

  std::vector<loop_infot> outermost_loops;
  for(const auto &[loop_head, loop] : natural_loops.loop_map)
  {
    if(nested_heads.find(loop_head) != nested_heads.end())
      continue;

    loop_infot info{loop_head, &loop, get_loop_exit(loop), {}};

    for(const auto &t : loop)
    {
      if(t == loop_head || !natural_loops.is_loop_header(t))
        continue;

      for(const auto &nested : natural_loops.loop_map.at(t))
      {
        info.nested_loops_end =
          std::max(info.nested_loops_end.value_or(0), nested->location_number);
      }
    }

    outermost_loops.push_back(info);
  }

  // loop_map is ordered by the addresses of the instructions. Process the
  // loops in program order instead, so that the order of the warnings does not
  // depend on the memory layout.
  std::sort(
    outermost_loops.begin(),
    outermost_loops.end(),
    [](const loop_infot &a, const loop_infot &b)
    { return a.head->location_number < b.head->location_number; });

  // Processing a loop inserts instructions, which does not invalidate any
  // std::list iterators, but must not erase any, or it would invalidate the
  // iterators in natural_loops and outermost_loops. goto_unwindt::unwind only
  // erases for k == 0, which the precondition of k_induction() excludes. The
  // SKIP instructions introduced during processing are removed once all loops
  // are done.
  for(const auto &info : outermost_loops)
  {
    if(info.nested_loops_end.has_value())
    {
      log.warning().source_location = info.head->source_location();
      log.warning() << "k-induction: this loop contains nested loops, which "
                    << "are not instrumented; the analysis of the "
                    << "instrumented program has to unwind them"
                    << messaget::eom;
    }

    process_loop(info);
  }

  remove_skip(goto_function.body);
}

void k_induction(
  goto_modelt &goto_model,
  bool base_case,
  bool step_case,
  unsigned k,
  message_handlert &message_handler)
{
  PRECONDITION(k >= 1);

  for(auto &gf_entry : goto_model.goto_functions.function_map)
  {
    k_inductiont(
      gf_entry.first,
      gf_entry.second,
      base_case,
      step_case,
      k,
      namespacet{goto_model.symbol_table},
      message_handler);
  }
}
