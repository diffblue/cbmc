/*******************************************************************\

Module: Aggressive slicer

Author: Elizabeth Polgreen, elizabeth.polgreen@cs.ox.ac.uk

\*******************************************************************/

/// \file
/// Aggressive program slicer

#include "aggressive_slicer.h"

#include <util/message.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/initialize_function.h>
#include <goto-programs/remove_calls_no_body.h>
#include <goto-programs/show_properties.h>

#include <analyses/call_graph_helpers.h>

#include "remove_function.h"

void aggressive_slicert::note_functions_to_keep(
  const irep_idt &destination_function)
{
  if(preserve_all_direct_paths)
  {
    /// Note that we have previously disconnected all nodes unreachable
    /// from the start function,
    /// which means that any reaching functions are also reachable from
    /// the start function.
    for(const auto &func :
        get_reaching_functions(call_graph, destination_function))
      functions_to_keep.insert(func);
  }
  else
  {
    for(const auto &func : get_shortest_function_path(
          call_graph, start_function, destination_function))
      functions_to_keep.insert(func);
  }
}

void aggressive_slicert::get_all_functions_containing_properties()
{
  const namespacet ns(goto_model.symbol_table);

  for(const auto &fct : goto_model.goto_functions.function_map)
  {
    if(!to_code_type(ns.lookup(fct.first).type).get_inlined())
    {
      for(const auto &ins : fct.second.body.instructions)
        if(ins.is_assert())
        {
          if(functions_to_keep.insert(fct.first).second)
            note_functions_to_keep(fct.first);
        }
    }
  }
}

void aggressive_slicert::find_functions_that_contain_name_snippet()
{
  for(const auto &name_snippet : name_snippets)
  {
    for(const auto &gf_entry : goto_model.goto_functions.function_map)
    {
      if(id2string(gf_entry.first).find(name_snippet) != std::string::npos)
        functions_to_keep.insert(gf_entry.first);
    }
  }
}

void aggressive_slicert::doit()
{
  messaget message(message_handler);

  functions_to_keep.insert(INITIALIZE_FUNCTION);
  functions_to_keep.insert(start_function);

  // if no properties are specified, preserve all functions containing
  // any property
  if(user_specified_properties.empty())
  {
    message.debug() << "No properties given, so aggressive slicer "
                    << "is running over all possible properties"
                    << messaget::eom;
    get_all_functions_containing_properties();
  }

  // if a name snippet is given, get list of all functions containing
  // name snippet to preserve
  if(!name_snippets.empty())
    find_functions_that_contain_name_snippet();

  for(const auto &p : user_specified_properties)
  {
    auto property_loc = find_property(p, goto_model.goto_functions);
    if(!property_loc.has_value())
      throw "unable to find property in call graph";
    note_functions_to_keep(property_loc.value().get_function());
  }

  // Add functions within distance of shortest path functions
  // to the list
  if(call_depth != 0)
  {
    for(const auto &func : get_functions_reachable_within_n_steps(
          call_graph, functions_to_keep, call_depth))
      functions_to_keep.insert(func);
  }

  message.debug() << "Preserving the following functions \n";
  for(const auto &func : functions_to_keep)
    message.debug() << func << messaget::eom;

  goto_functionst removed_functions;
  for(const auto &gf_entry : goto_model.goto_functions.function_map)
  {
    if(functions_to_keep.find(gf_entry.first) == functions_to_keep.end())
    {
      if(gf_entry.second.body_available())
        removed_functions.function_map[gf_entry.first];
      remove_function(goto_model, gf_entry.first, message_handler);
    }
  }

  // A call of a function whose body was removed is to have no effect other than
  // evaluating its arguments and assigning a nondeterministic value to its lhs,
  // as otherwise symbolic execution adds a failing no-body assertion at it.
  // Callees are looked up in removed_functions only, so that the calls of
  // functions that had no body before keep their no-body assertions.
  remove_calls_no_bodyt remove_calls_no_body;
  for(auto &gf_entry : goto_model.goto_functions.function_map)
  {
    remove_calls_no_body(
      gf_entry.second.body, removed_functions, message_handler);
  }
}
