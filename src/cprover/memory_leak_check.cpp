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
