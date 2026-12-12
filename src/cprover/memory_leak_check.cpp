/*******************************************************************\

Module: Memory Leak Check

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Memory Leak Check

#include "memory_leak_check.h"

#include <util/c_types.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/symbol.h>

#include <goto-programs/goto_model.h>

#include <set>

const irep_idt &memory_leak_tracked_object_identifier()
{
  static const irep_idt identifier = "memory_leak::tracked_object";
  return identifier;
}

/// Returns the instructions that are inserted after the call to malloc \p
/// call: the leak variable may take the value of the result of malloc.
static goto_programt malloc_instrumentation(
  const symbol_exprt &leak,
  const goto_programt::instructiont &call)
{
  goto_programt result;

  if(call.call_lhs().is_nil())
    return result;

  auto record = side_effect_expr_nondett(bool_typet(), call.source_location());
  auto new_value = if_exprt(
    std::move(record),
    typecast_exprt::conditional_cast(call.call_lhs(), leak.type()),
    leak);
  result.add(goto_programt::make_assignment(leak, std::move(new_value)));

  return result;
}

/// Returns the instructions that are inserted before the call to free \p call:
/// the leak variable is reset when the object that is tracked is freed.
static goto_programt free_instrumentation(
  const symbol_exprt &leak,
  const goto_programt::instructiont &call)
{
  goto_programt result;

  if(
    call.call_arguments().size() != 1 ||
    call.call_arguments()[0].type().id() != ID_pointer)
  {
    return result;
  }

  auto pointer =
    typecast_exprt::conditional_cast(call.call_arguments()[0], leak.type());
  auto new_value = if_exprt(
    equal_exprt(pointer, leak),
    null_pointer_exprt(to_pointer_type(leak.type())),
    leak);
  result.add(goto_programt::make_assignment(leak, std::move(new_value)));

  return result;
}

void memory_leak_check(goto_modelt &goto_model)
{
  // __CPROVER_memory_leak is not used, as the encoding ignores assignments
  // to symbols with the prefix __CPROVER_.
  symbolt leak_symbol{
    memory_leak_tracked_object_identifier(), pointer_type(empty_typet()), ID_C};
  leak_symbol.base_name = "tracked_object";
  leak_symbol.pretty_name = "tracked_object";
  leak_symbol.is_lvalue = true;
  leak_symbol.is_static_lifetime = true;
  leak_symbol.is_state_var = true;
  const auto leak = leak_symbol.symbol_expr();
  goto_model.symbol_table.add(leak_symbol);

  const auto entry_point = goto_functionst::entry_point();

  for(auto &f : goto_model.goto_functions.function_map)
  {
    auto &body = f.second.body;

    if(f.first == entry_point && !body.instructions.empty())
    {
      // No object is tracked initially.
      goto_programt initialization;
      initialization.add(goto_programt::make_assignment(
        leak, null_pointer_exprt(to_pointer_type(leak.type()))));
      body.insert_before_swap(body.instructions.begin(), initialization);
    }

    for(auto it = body.instructions.begin(); it != body.instructions.end();
        it++)
    {
      if(it->is_function_call() && it->call_function().id() == ID_symbol)
      {
        const auto &identifier =
          to_symbol_expr(it->call_function()).identifier();

        if(identifier == "malloc")
        {
          auto instrumentation = malloc_instrumentation(leak, *it);
          auto n = instrumentation.instructions.size();
          body.insert_before_swap(std::next(it), instrumentation);
          it = std::next(it, n);
        }
        else if(identifier == "free")
        {
          auto instrumentation = free_instrumentation(leak, *it);
          auto n = instrumentation.instructions.size();
          body.insert_before_swap(it, instrumentation);
          it = std::next(it, n);
        }
      }
      else if(it->is_end_function() && f.first == entry_point)
      {
        // the tracked object must have been freed when the program ends
        source_locationt source_location;
        source_location.set_function(f.first);
        source_location.set_property_class("memory-leak");
        source_location.set_comment("dynamically allocated memory never freed");
        goto_programt assertion;
        assertion.add(goto_programt::make_assertion(
          equal_exprt(leak, null_pointer_exprt(to_pointer_type(leak.type()))),
          source_location));
        body.insert_before_swap(it, assertion);
        it = std::next(it);
      }
    }
  }

  goto_model.goto_functions.update();
}

/// Returns true when the instruction \p instruction may make the tracked
/// object \p leak non-NULL.  These are the assignments that follow the calls
/// to malloc, and calls to functions with a body, which may call malloc.
/// The initialization (with NULL) and the assignments before the calls to
/// free (which yield NULL or the previous value) preserve NULL.
static bool may_set_tracked_object(
  const symbol_exprt &leak,
  const goto_programt::instructiont &instruction,
  const goto_functionst &goto_functions)
{
  if(instruction.is_assign())
  {
    if(instruction.assign_lhs() != leak)
      return false;

    const auto &rhs = instruction.assign_rhs();

    if(rhs.is_constant() && to_constant_expr(rhs).is_null_pointer())
      return false; // initialization

    if(
      rhs.id() == ID_if && to_if_expr(rhs).true_case().is_constant() &&
      to_constant_expr(to_if_expr(rhs).true_case()).is_null_pointer() &&
      to_if_expr(rhs).false_case() == leak)
    {
      return false; // free
    }

    return true;
  }
  else if(instruction.is_function_call())
  {
    const auto &function = instruction.call_function();
    if(function.id() != ID_symbol)
      return true;
    auto f_it =
      goto_functions.function_map.find(to_symbol_expr(function).identifier());
    return f_it == goto_functions.function_map.end() ||
           f_it->second.body_available();
  }
  else
    return false;
}

void memory_leak_assumptions(goto_modelt &goto_model)
{
  const auto f_it =
    goto_model.goto_functions.function_map.find(goto_functionst::entry_point());

  if(
    f_it == goto_model.goto_functions.function_map.end() ||
    !goto_model.symbol_table.has_symbol(
      memory_leak_tracked_object_identifier()))
  {
    return;
  }

  const auto leak =
    goto_model.symbol_table.lookup_ref(memory_leak_tracked_object_identifier())
      .symbol_expr();
  auto &body = f_it->second.body;
  const auto null = null_pointer_exprt(to_pointer_type(leak.type()));

  // Forward analysis: at which instructions is the tracked object NULL on
  // all paths that reach them?  This holds after the initialization and
  // until the first instruction that may set it.
  using target_sett =
    std::set<goto_programt::const_targett, goto_programt::target_less_than>;
  target_sett maybe_set, reached;
  std::vector<goto_programt::const_targett> queue;

  auto add = [&](goto_programt::const_targett t, bool is_maybe_set)
  {
    if(is_maybe_set)
    {
      if(maybe_set.insert(t).second)
        queue.push_back(t);
      reached.insert(t);
    }
    else if(reached.insert(t).second)
      queue.push_back(t);
  };

  if(body.instructions.empty())
    return;

  // The tracked object is unknown before the initialization.
  add(body.instructions.begin(), true);

  while(!queue.empty())
  {
    auto t = queue.back();
    queue.pop_back();

    bool out_maybe_set = maybe_set.find(t) != maybe_set.end();

    if(t->is_assign() && t->assign_lhs() == leak)
    {
      const auto &rhs = t->assign_rhs();
      if(rhs.is_constant() && to_constant_expr(rhs).is_null_pointer())
        out_maybe_set = false;
    }

    if(may_set_tracked_object(leak, *t, goto_model.goto_functions))
      out_maybe_set = true;

    for(auto &successor : body.get_successors(t))
      add(successor, out_maybe_set);
  }

  // Assume that the tracked object is NULL before the instructions that add
  // a condition to the proof obligations, where this holds.
  for(auto it = body.instructions.begin(); it != body.instructions.end(); it++)
  {
    if(
      reached.find(it) == reached.end() ||
      maybe_set.find(it) != maybe_set.end())
    {
      continue;
    }

    if((it->is_goto() && !it->condition().is_true()) || it->is_assume())
    {
      goto_programt assumption;
      assumption.add(goto_programt::make_assumption(
        equal_exprt(leak, null), it->source_location()));
      body.insert_before_swap(it, assumption);
      it++;
    }
  }

  goto_model.goto_functions.update();
}
