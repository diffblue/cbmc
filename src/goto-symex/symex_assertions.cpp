/*******************************************************************\

Module: Assertions that Symbolic Execution Adds

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// The assertions that symbolic execution adds to those of the goto program

#include "symex_assertions.h"

#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/namespace.h>
#include <util/std_expr.h>

#include <goto-programs/goto_functions.h>
#include <goto-programs/set_properties.h>

#include <analyses/call_graph.h>

#include "shadow_memory.h"
#include "symex_config.h"

#include <algorithm>
#include <vector>

/// Whether goto_symext::symex_goto may replace the loop that \p backward_goto
/// closes by an assumption: `label: goto label;`, `do {} while(c);`, and
/// `while(c);` when the guard of \p backward_goto simplifies to true.  This
/// ignores the guard, so it may also hold for a loop that symbolic execution
/// unwinds, but it holds for each loop that symbolic execution replaces.
static bool may_be_self_loop(goto_programt::const_targett backward_goto)
{
  const goto_programt::const_targett target = backward_goto->get_target();
  return target == backward_goto ||
         (backward_goto->incoming_edges.size() == 1 &&
          *backward_goto->incoming_edges.begin() == target &&
          target->is_goto());
}

std::map<irep_idt, symex_assertiont> potential_symex_assertions(
  const goto_functionst &goto_functions,
  const namespacet &ns,
  const symex_configt &config)
{
  std::map<irep_idt, symex_assertiont> result;

  // goto_symext adds all of these only with unwinding assertions
  if(!config.unwinding_assertions)
    return result;

  const auto add = [&result](
                     const irep_idt &property_id,
                     const irep_idt &property_class,
                     const std::string &description,
                     exprt condition,
                     const irep_idt &function_id,
                     goto_programt::const_targett site)
  {
    if(result.find(property_id) != result.end())
      return;

    source_locationt source_location = site->source_location();
    source_location.set_property_id(property_id);
    source_location.set_property_class(property_class);
    source_location.set_comment(description);
    result.emplace(
      property_id,
      symex_assertiont{
        function_id,
        site,
        goto_programt::make_assertion(
          std::move(condition), std::move(source_location))});
  };

  // A call is recursive if the caller and the callee are in the same strongly
  // connected component of the call graph (function pointers have been
  // removed).
  const call_grapht::directed_grapht call_graph =
    call_grapht{goto_functions}.get_directed_graph();
  std::vector<call_grapht::directed_grapht::node_indext> component;
  call_graph.SCCs(component);
  const auto is_recursive_call =
    [&call_graph, &component](const irep_idt &caller, const irep_idt &callee)
  {
    const auto caller_node = call_graph.get_node_index(caller);
    const auto callee_node = call_graph.get_node_index(callee);
    return caller_node.has_value() && callee_node.has_value() &&
           component[*caller_node] == component[*callee_node];
  };

  for(const auto &function : goto_functions.sorted())
  {
    const irep_idt &function_id = function->first;
    const goto_programt &body = function->second.body;

    forall_goto_program_instructions(it, body)
    {
      if(it->is_backwards_goto())
      {
        if(config.self_loops_to_assumptions && may_be_self_loop(it))
          continue;

        // goto_symext::loop_bound_exceeded
        add(
          unwinding_assertion_property_id(*it),
          "unwind",
          unwinding_assertion_description(*it),
          boolean_negate(it->condition()),
          function_id,
          it);
      }
      else if(it->is_function_call() && it->call_function().id() == ID_symbol)
      {
        const irep_idt &callee =
          to_symbol_expr(it->call_function()).identifier();

        // goto_symext::symex_function_call_symbol handles these itself
        if(
          callee == CPROVER_PREFIX SHADOW_MEMORY_GET_FIELD ||
          callee == CPROVER_PREFIX SHADOW_MEMORY_SET_FIELD)
        {
          continue;
        }

        const auto callee_it = goto_functions.function_map.find(callee);
        if(callee_it == goto_functions.function_map.end())
          continue;

        // goto_symext::symex_function_call_post_clean
        if(!callee_it->second.body_available())
        {
          add(
            no_body_property_id(*it, callee),
            "no-body",
            no_body_assertion_description(ns.lookup(callee)),
            false_exprt{},
            function_id,
            it);
        }
        else if(is_recursive_call(function_id, callee))
        {
          add(
            recursion_property_id(callee),
            "recursion",
            recursion_assertion_description(),
            false_exprt{},
            function_id,
            it);
        }
      }
    }
  }

  return result;
}

std::map<irep_idt, goto_programt>
as_goto_programs(const std::map<irep_idt, symex_assertiont> &symex_assertions)
{
  std::map<irep_idt, std::vector<const symex_assertiont *>> by_function;
  for(const auto &entry : symex_assertions)
    by_function[entry.second.function_id].push_back(&entry.second);

  std::map<irep_idt, goto_programt> result;
  for(auto &entry : by_function)
  {
    std::stable_sort(
      entry.second.begin(),
      entry.second.end(),
      [](const symex_assertiont *a, const symex_assertiont *b)
      { return a->site->location_number < b->site->location_number; });

    goto_programt &goto_program = result[entry.first];
    for(const symex_assertiont *symex_assertion : entry.second)
      goto_program.add(goto_programt::instructiont{symex_assertion->assertion});
  }

  return result;
}
