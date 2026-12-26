/*******************************************************************\

Module: Dynamic frame condition checking for function contracts

Author: Remi Delmas, delmasrd@amazon.com
Date: February 2023

\*******************************************************************/
#include "dfcc_contract_clauses_codegen.h"

#include <util/c_types.h>
#include <util/expr_util.h>
#include <util/invariant.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/std_expr.h>

#include <goto-programs/goto_model.h>

#include <ansi-c/c_expr.h>
#include <ansi-c/goto-conversion/destructor.h>
#include <goto-instrument/contracts/utils.h>
#include <langapi/language_util.h>

#include "dfcc_library.h"
#include "dfcc_utils.h"

dfcc_contract_clauses_codegent::dfcc_contract_clauses_codegent(
  goto_modelt &goto_model,
  message_handlert &message_handler,
  dfcc_libraryt &library)
  : goto_model(goto_model),
    message_handler(message_handler),
    log(message_handler),
    library(library),
    ns(goto_model.symbol_table)
{
}

/// Throws an invalid_input_exceptiont if \p program, the code generated
/// for an assigns or frees clause after inlining the functions called in its
/// conditions, has a loop. The error names the function that the loop comes
/// from; \p clause is the kind of clause.
static void check_loop_free(
  const goto_programt &program,
  const std::string &clause,
  const namespacet &ns,
  messaget &log)
{
  if(is_loop_free(program, ns, log))
    return;

  for(const auto &instruction : program.instructions)
  {
    if(instruction.is_backwards_goto())
    {
      const source_locationt &location = instruction.source_location();
      throw invalid_source_file_exceptiont{
        "Function " + id2string(location.get_function()) +
          ", called in the condition of a conditional target of " + clause +
          " clause, contains a loop.\nPlease unwind this loop before "
          "applying contracts.",
        location};
    }
  }

  throw invalid_input_exceptiont{
    "The code for " + clause +
    " clause contains a loop.\nPlease unwind loops in the functions called "
    "in its conditions before applying contracts."};
}

void dfcc_contract_clauses_codegent::gen_spec_assigns_instructions(
  const irep_idt &language_mode,
  const exprt::operandst &assigns_clause,
  goto_programt &dest)
{
  for(const auto &expr : assigns_clause)
  {
    if(
      auto target_group =
        expr_try_dynamic_cast<conditional_target_group_exprt>(expr))
    {
      encode_assignable_target_group(language_mode, *target_group, dest);
    }
    else
    {
      encode_assignable_target(language_mode, expr, dest);
    }
  }

  // inline resulting program and check for loops
  inline_and_check_warnings(dest);
  dest.update();
  check_loop_free(dest, "an assigns", ns, log);
}

void dfcc_contract_clauses_codegent::gen_spec_frees_instructions(
  const irep_idt &language_mode,
  const exprt::operandst &frees_clause,
  goto_programt &dest)
{
  for(const auto &expr : frees_clause)
  {
    if(
      auto target_group =
        expr_try_dynamic_cast<conditional_target_group_exprt>(expr))
    {
      encode_freeable_target_group(language_mode, *target_group, dest);
    }
    else
    {
      encode_freeable_target(language_mode, expr, dest);
    }
  }

  // inline resulting program and check for loops
  inline_and_check_warnings(dest);
  check_loop_free(dest, "a frees", ns, log);
}

void dfcc_contract_clauses_codegent::encode_assignable_target_group(
  const irep_idt &language_mode,
  const conditional_target_group_exprt &group,
  goto_programt &dest)
{
  const source_locationt &source_location = group.source_location();

  // clean up side effects from the condition expression if needed
  cleanert cleaner(goto_model.symbol_table, log.get_message_handler());
  exprt condition(group.condition());
  std::list<irep_idt> new_vars;
  if(has_subexpr(condition, ID_side_effect))
    new_vars = cleaner.clean(condition, dest, language_mode);

  // Jump target if condition is false
  auto goto_instruction = dest.add(goto_programt::make_incomplete_goto(
    boolean_negate(condition), source_location));

  for(const auto &target : group.targets())
    encode_assignable_target(language_mode, target, dest);

  auto label_instruction = dest.add(goto_programt::make_skip(source_location));
  goto_instruction->complete_goto(label_instruction);

  destruct_locals(new_vars, dest, ns);
}

void dfcc_contract_clauses_codegent::encode_assignable_target(
  const irep_idt &language_mode,
  const exprt &target,
  goto_programt &dest)
{
  const source_locationt &source_location = target.source_location();

  if(can_cast_expr<side_effect_expr_function_callt>(target))
  {
    // A function call target `foo(params)` becomes `CALL foo(params);`
    const auto &funcall = to_side_effect_expr_function_call(target);
    code_function_callt code_function_call(to_symbol_expr(funcall.function()));
    auto &arguments = code_function_call.arguments();
    for(auto &arg : funcall.arguments())
      arguments.emplace_back(arg);
    dest.add(
      goto_programt::make_function_call(code_function_call, source_location));
  }
  else if(is_assignable(target))
  {
    // An lvalue `target` becomes
    //` CALL __CPROVER_assignable(&target, sizeof(target), is_ptr_to_ptr);`
    const auto &size =
      size_of_expr(target.type(), namespacet(goto_model.symbol_table));

    if(!size.has_value())
    {
      throw invalid_source_file_exceptiont{
        "no definite size for lvalue assigns clause target " +
          from_expr_using_mode(ns, language_mode, target),
        target.source_location()};
    }
    // we have to build the symbol manually because it might not
    // be present in the symbol table if the user program does not already
    // use it.
    code_function_callt code_function_call(
      symbol_exprt(CPROVER_PREFIX "assignable", empty_typet()));
    auto &arguments = code_function_call.arguments();

    // ptr
    arguments.emplace_back(typecast_exprt::conditional_cast(
      address_of_exprt{target}, pointer_type(empty_typet())));

    // size
    arguments.emplace_back(size.value());

    // is_ptr_to_ptr
    arguments.emplace_back(make_boolean_expr(target.type().id() == ID_pointer));

    dest.add(
      goto_programt::make_function_call(code_function_call, source_location));
  }
  else
  {
    // any other type of target is unsupported
    throw invalid_source_file_exceptiont(
      "unsupported assigns clause target " +
        from_expr_using_mode(ns, language_mode, target),
      target.source_location());
  }
}

void dfcc_contract_clauses_codegent::encode_freeable_target_group(
  const irep_idt &language_mode,
  const conditional_target_group_exprt &group,
  goto_programt &dest)
{
  const source_locationt &source_location = group.source_location();

  // clean up side effects from the condition expression if needed
  cleanert cleaner(goto_model.symbol_table, log.get_message_handler());
  exprt condition(group.condition());
  std::list<irep_idt> new_vars;
  if(has_subexpr(condition, ID_side_effect))
    new_vars = cleaner.clean(condition, dest, language_mode);

  // Jump target if condition is false
  auto goto_instruction = dest.add(goto_programt::make_incomplete_goto(
    boolean_negate(condition), source_location));

  for(const auto &target : group.targets())
    encode_freeable_target(language_mode, target, dest);

  auto label_instruction = dest.add(goto_programt::make_skip(source_location));
  goto_instruction->complete_goto(label_instruction);

  destruct_locals(new_vars, dest, ns);
}

void dfcc_contract_clauses_codegent::encode_freeable_target(
  const irep_idt &language_mode,
  const exprt &target,
  goto_programt &dest)
{
  const source_locationt &source_location = target.source_location();

  if(can_cast_expr<side_effect_expr_function_callt>(target))
  {
    const auto &funcall = to_side_effect_expr_function_call(target);
    if(can_cast_expr<symbol_exprt>(funcall.function()))
    {
      // for calls to user-defined functions a call expression `foo(params)`
      // becomes an instruction `CALL foo(params);`
      code_function_callt code_function_call(
        to_symbol_expr(funcall.function()));
      auto &arguments = code_function_call.arguments();
      for(auto &arg : funcall.arguments())
        arguments.emplace_back(arg);
      dest.add(
        goto_programt::make_function_call(code_function_call, source_location));
    }
  }
  else if(can_cast_type<pointer_typet>(target.type()))
  {
    // A plain `target` becomes `CALL __CPROVER_freeable(target);`
    code_function_callt code_function_call(
      dfcc_utilst::get_function_symbol(
        goto_model.symbol_table, CPROVER_PREFIX "freeable")
        .symbol_expr());
    auto &arguments = code_function_call.arguments();
    arguments.emplace_back(target);

    dest.add(
      goto_programt::make_function_call(code_function_call, source_location));
  }
  else
  {
    // any other type of target is unsupported
    throw invalid_source_file_exceptiont(
      "unsupported frees clause target " +
        from_expr_using_mode(ns, language_mode, target),
      target.source_location());
  }
}

void dfcc_contract_clauses_codegent::record_function_bodies()
{
  for(const auto &entry : goto_model.goto_functions.function_map)
    function_bodies.function_map[entry.first].copy_from(entry.second);
  function_bodies_recorded = true;
}

/// Adds to \p function_bodies the functions with body that \p goto_program
/// calls, directly or indirectly, and that are missing from
/// \p function_bodies, taking them from \p goto_functions.
static void add_missing_callees(
  const goto_programt &goto_program,
  const goto_functionst &goto_functions,
  goto_functionst &function_bodies,
  std::set<irep_idt> &visited)
{
  for(const auto &instruction : goto_program.instructions)
  {
    if(
      !instruction.is_function_call() ||
      instruction.call_function().id() != ID_symbol)
    {
      continue;
    }

    const irep_idt &callee =
      to_symbol_expr(instruction.call_function()).identifier();
    if(!visited.insert(callee).second)
      continue;

    auto recorded = function_bodies.function_map.find(callee);
    if(recorded == function_bodies.function_map.end())
    {
      auto current = goto_functions.function_map.find(callee);
      if(current == goto_functions.function_map.end())
        continue;
      recorded =
        function_bodies.function_map.emplace(callee, goto_functiont{}).first;
      recorded->second.copy_from(current->second);
    }

    add_missing_callees(
      recorded->second.body, goto_functions, function_bodies, visited);
  }
}

void dfcc_contract_clauses_codegent::inline_and_check_warnings(
  goto_programt &goto_program)
{
  std::set<irep_idt> no_body;
  std::set<irep_idt> missing_function;
  std::set<irep_idt> recursive_call;
  std::set<irep_idt> not_enough_arguments;

  // we inspect all warnings ourselves, no need to surface them
  null_message_handlert null_message_handler;
  // dfcct::transform_goto_model records the bodies before it generates any
  // instructions for clauses
  PRECONDITION(function_bodies_recorded);
  // functions created after the bodies were recorded are used as they are
  std::set<irep_idt> visited;
  add_missing_callees(
    goto_program, goto_model.goto_functions, function_bodies, visited);
  dfcc_utilst::inline_program(
    function_bodies,
    ns,
    goto_program,
    no_body,
    recursive_call,
    missing_function,
    not_enough_arguments,
    null_message_handler);
  // renumber with the counter of the model that the program becomes part of
  goto_model.goto_functions.update(goto_program);

  // check that the only no body / missing functions are the cprover builtins
  for(const auto &id : no_body)
  {
    INVARIANT(
      library.is_front_end_builtin(id),
      "no body for '" + id2string(id) + "' when inlining goto program");
  }

  for(auto it : missing_function)
  {
    INVARIANT(
      library.is_front_end_builtin(it),
      "missing function '" + id2string(it) + "' when inlining goto program");
  }

  INVARIANT(
    recursive_call.empty(), "recursive calls found when inlining goto program");

  INVARIANT(
    not_enough_arguments.empty(),
    "not enough arguments when inlining goto program");
}
