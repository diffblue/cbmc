/*******************************************************************\

Module: Link Goto Programs

Author: Michael Tautschnig, Daniel Kroening

\*******************************************************************/

/// \file
/// Link Goto Programs

#include "link_goto_model.h"
#include <linking/linking_class.h>

#include <util/expr_initializer.h>
#include <util/fresh_symbol.h>
#include <util/message.h>
#include <util/rename_symbol.h>
#include <util/symbol.h>

#include <linking/layout_compatibility.h>

#include "goto_model.h"

#include <unordered_set>

static void rename_symbols_in_function(
  goto_functionst::goto_functiont &function,
  const rename_symbolt &rename_symbol)
{
  for(auto &identifier : function.parameter_identifiers)
  {
    auto entry = rename_symbol.expr_map.find(identifier);
    if(entry != rename_symbol.expr_map.end())
      identifier = entry->second;
  }

  for(auto &instruction : function.body.instructions)
  {
    rename_symbol(instruction.code_nonconst());

    if(instruction.has_condition())
      rename_symbol(instruction.condition_nonconst());
  }
}

/// Link a set of goto functions, considering weak symbols
/// and symbol renaming
static bool link_functions(
  symbol_tablet &dest_symbol_table,
  goto_functionst &dest_functions,
  const symbol_tablet &src_symbol_table,
  goto_functionst &src_functions,
  const rename_symbolt &rename_dest_symbol,
  const rename_symbolt &rename_src_symbol,
  const std::unordered_set<irep_idt> &weak_symbols)
{
  namespacet ns(dest_symbol_table);
  namespacet src_ns(src_symbol_table);

  // rename existing functions if linking requires us to do so
  for(const auto &rename_entry : rename_dest_symbol.expr_map)
  {
    auto fn_candidate = dest_functions.function_map.find(rename_entry.first);
    if(fn_candidate == dest_functions.function_map.end())
      continue;

    dest_functions.function_map.insert(
      {rename_entry.second, std::move(fn_candidate->second)});
    dest_functions.function_map.erase(fn_candidate);
  }

  // rename symbols in existing functions
  for(auto &dest_entry : dest_functions.function_map)
    rename_symbols_in_function(dest_entry.second, rename_dest_symbol);

  // merge functions
  for(auto &gf_entry : src_functions.function_map)
  {
    // the function might have been renamed
    rename_symbolt::expr_mapt::const_iterator e_it =
      rename_src_symbol.expr_map.find(gf_entry.first);

    irep_idt final_id = gf_entry.first;

    if(e_it != rename_src_symbol.expr_map.end())
      final_id=e_it->second;

    // already there?
    goto_functionst::function_mapt::iterator dest_f_it=
      dest_functions.function_map.find(final_id);

    goto_functionst::goto_functiont &src_func = gf_entry.second;
    if(dest_f_it==dest_functions.function_map.end()) // not there yet
    {
      rename_symbols_in_function(src_func, rename_src_symbol);
      dest_functions.function_map.emplace(final_id, std::move(src_func));
    }
    else // collision!
    {
      goto_functionst::goto_functiont &in_dest_symbol_table = dest_f_it->second;

      if(in_dest_symbol_table.body.instructions.empty() ||
         weak_symbols.find(final_id)!=weak_symbols.end())
      {
        // the one with body wins!
        rename_symbols_in_function(src_func, rename_src_symbol);

        in_dest_symbol_table.body.swap(src_func.body);
        in_dest_symbol_table.parameter_identifiers.swap(
          src_func.parameter_identifiers);
      }
      else if(
        src_func.body.instructions.empty() ||
        src_ns.lookup(gf_entry.first).is_weak)
      {
        // just keep the old one in dest
      }
      else if(to_code_type(ns.lookup(final_id).type).get_inlined())
      {
        // ok, we silently ignore
      }
    }
  }

  return false;
}

std::optional<replace_symbolt::expr_mapt> link_goto_model(
  goto_modelt &dest,
  goto_modelt &&src,
  message_handlert &message_handler)
{
  std::unordered_set<irep_idt> weak_symbols;

  for(const auto &symbol_pair : dest.symbol_table.symbols)
  {
    if(symbol_pair.second.is_weak)
      weak_symbols.insert(symbol_pair.first);
  }

  linkingt linking(dest.symbol_table, message_handler);

  if(linking.link(src.symbol_table))
  {
    messaget log{message_handler};
    log.error() << "typechecking main failed" << messaget::eom;
    return {};
  }

  if(link_functions(
       dest.symbol_table,
       dest.goto_functions,
       src.symbol_table,
       src.goto_functions,
       linking.rename_main_symbol,
       linking.rename_new_symbol,
       weak_symbols))
  {
    messaget log{message_handler};
    log.error() << "linking failed" << messaget::eom;
    return {};
  }

  return linking.object_type_updates.get_expr_map();
}

/// The callee of the function call at \p call has a type other than the one
/// that the calling module declared. Convert the arguments to the callee's
/// parameter types, and its return value to the type of the call's left-hand
/// side.
/// \return the last instruction that belongs to the call
static goto_programt::targett convert_call(
  symbol_table_baset &symbol_table,
  const namespacet &ns,
  const irep_idt &function_id,
  goto_programt &body,
  goto_programt::targett call)
{
  const code_typet &callee_type = to_code_type(call->call_function().type());
  const code_typet::parameterst &parameters = callee_type.parameters();

  auto &arguments = call->call_arguments();
  for(std::size_t i = 0; i < arguments.size() && i < parameters.size(); ++i)
  {
    const typet &parameter_type = parameters[i].type();
    if(
      arguments[i].type() != parameter_type &&
      layout_compatibility(arguments[i].type(), parameter_type, ns) !=
        layout_compatibilityt::INCOMPATIBLE)
    {
      arguments[i] = layout_convert(arguments[i], parameter_type, ns);
    }
  }

  const typet return_type = callee_type.return_type();
  if(call->call_lhs().is_nil() || call->call_lhs().type() == return_type)
    return call;

  const source_locationt source_location = call->source_location();
  const exprt old_lhs = call->call_lhs();

  if(
    layout_compatibility(return_type, old_lhs.type(), ns) ==
    layout_compatibilityt::INCOMPATIBLE)
  {
    call->call_lhs() = typecast_exprt{old_lhs, return_type};
    return call;
  }

  if(return_type.id() == ID_empty)
  {
    // the calling module declared a zero-sized return type
    call->call_lhs().make_nil();
    auto zero = zero_initializer(old_lhs.type(), source_location, ns);
    CHECK_RETURN(zero.has_value());
    return body.insert_after(
      call, goto_programt::make_assignment(old_lhs, *zero, source_location));
  }

  const irep_idt mode = ns.lookup(function_id).mode;
  const irep_idt callee_name =
    call->call_function().id() == ID_symbol
      ? ns.lookup(to_symbol_expr(call->call_function()).identifier()).base_name
      : irep_idt{"function"};
  const symbol_exprt tmp = get_fresh_aux_symbol(
                             return_type,
                             id2string(function_id),
                             "return_value_" + id2string(callee_name),
                             source_location,
                             mode,
                             symbol_table)
                             .symbol_expr();

  // declare the temporary such that jumps to the call also reach the
  // declaration
  goto_programt::instructiont decl =
    goto_programt::make_decl(tmp, source_location);
  body.insert_before_swap(call, decl);
  ++call;

  // a scalar return value is converted by its value, as it always was; only
  // aggregates are converted by their layout
  const auto is_aggregate = [](const typet &type)
  {
    return type.id() == ID_struct || type.id() == ID_union ||
           type.id() == ID_array || type.id() == ID_struct_tag ||
           type.id() == ID_union_tag;
  };
  const exprt value = is_aggregate(return_type) || is_aggregate(old_lhs.type())
                        ? layout_convert(tmp, old_lhs.type(), ns)
                        : typecast_exprt::conditional_cast(tmp, old_lhs.type());

  call->call_lhs() = tmp;
  const auto assignment = body.insert_after(
    call, goto_programt::make_assignment(old_lhs, value, source_location));
  return body.insert_after(
    assignment, goto_programt::make_dead(tmp, source_location));
}

void finalize_linking(
  goto_modelt &dest,
  const replace_symbolt::expr_mapt &type_updates)
{
  casting_replace_symbolt object_type_updates{dest.symbol_table};
  object_type_updates.get_expr_map().insert(
    type_updates.begin(), type_updates.end());

  goto_functionst &dest_functions = dest.goto_functions;
  symbol_tablet &dest_symbol_table = dest.symbol_table;

  // apply macros
  rename_symbolt macro_application;

  for(const auto &symbol_pair : dest_symbol_table.symbols)
  {
    if(symbol_pair.second.is_macro && !symbol_pair.second.is_type)
    {
      const symbolt &symbol = symbol_pair.second;

      INVARIANT(symbol.value.id() == ID_symbol, "must have symbol");
      const irep_idt &id = to_symbol_expr(symbol.value).identifier();

#if 0
      if(!base_type_eq(symbol.type, ns.lookup(id).type, ns))
      {
        std::cerr << symbol << '\n';
        std::cerr << ns.lookup(id) << '\n';
      }
      INVARIANT(base_type_eq(symbol.type, ns.lookup(id).type, ns),
                "type matches");
#endif

      macro_application.insert_expr(symbol.name, id);
    }
  }

  if(!macro_application.expr_map.empty())
  {
    for(auto &gf_entry : dest_functions.function_map)
      rename_symbols_in_function(gf_entry.second, macro_application);
  }

  if(!object_type_updates.empty())
  {
    const namespacet ns{dest_symbol_table};

    for(auto &gf_entry : dest_functions.function_map)
    {
      goto_programt &body = gf_entry.second.body;
      for(auto it = body.instructions.begin(); it != body.instructions.end();
          ++it)
      {
        if(it->is_function_call())
        {
          const typet use_type = it->call_function().type();
          object_type_updates(it->call_function());
          for(auto &argument : it->call_arguments())
            object_type_updates(argument);
          if(it->call_lhs().is_not_nil())
            object_type_updates(it->call_lhs());

          if(it->call_function().type() != use_type)
          {
            it = convert_call(dest_symbol_table, ns, gf_entry.first, body, it);
          }
        }
        else
        {
          it->transform(
            [&object_type_updates](exprt expr)
            {
              const bool changed = !object_type_updates.replace(expr);
              return changed ? std::optional<exprt>{expr} : std::nullopt;
            });
        }
      }
    }
  }
}
