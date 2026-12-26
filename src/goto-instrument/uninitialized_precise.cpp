/*******************************************************************\

Module: Precise uninitialized variable check using shadow memory

Author: Kiro

\*******************************************************************/

/// \file
/// Instruments a goto model with shadow-memory-based uninitialized
/// variable checks.

#include "uninitialized_precise.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/pointer_expr.h>
#include <util/prefix.h>
#include <util/std_expr.h>
#include <util/string_constant.h>
#include <util/symbol.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/initialize_function.h>

#include <analyses/dirty.h>

#include <algorithm>
#include <map>

static const irep_idt FIELD_NAME = "__uninit";
static unsigned tmp_counter = 0;

/// Build the field name argument in the format the C frontend uses:
/// cast(address_of(string[0]), void*)
static exprt field_name_arg()
{
  string_constantt str{FIELD_NAME};
  index_exprt idx{str, from_integer(0, c_index_type())};
  address_of_exprt addr{idx};
  return typecast_exprt{addr, pointer_type(empty_typet{})};
}

static exprt char_one()
{
  return from_integer(1, char_type());
}

static exprt char_zero()
{
  return from_integer(0, char_type());
}

/// The shadow-memory built-in \p name, with the type that the C front end
/// gives it (see c_typecheck_shadow_memory_builtin.cpp).
static symbol_exprt shadow_memory_builtin(const irep_idt &name)
{
  const typet return_type = name == CPROVER_PREFIX "get_field"
                              ? typet{signed_int_type()}
                              : typet{void_type()};
  code_typet type{{}, return_type};
  type.make_ellipsis();
  return symbol_exprt{name, std::move(type)};
}

/// Insert `__CPROVER_set_field(&lhs, FIELD_NAME, 1)` after \p target.
static void insert_set_field(
  goto_programt &body,
  goto_programt::targett target,
  const exprt &lhs)
{
  const auto loc = target->source_location();
  code_function_callt call{
    shadow_memory_builtin(CPROVER_PREFIX "set_field"),
    {address_of_exprt{lhs}, field_name_arg(), char_one()}};
  call.add_source_location() = loc;
  body.insert_after(target, goto_programt::make_function_call(call, loc));
}

/// Insert `__CPROVER_set_field(ptr, FIELD_NAME, 1)` after \p target.
static void insert_set_field_ptr(
  goto_programt &body,
  goto_programt::targett target,
  const exprt &pointer)
{
  const auto loc = target->source_location();
  code_function_callt call{
    shadow_memory_builtin(CPROVER_PREFIX "set_field"),
    {pointer, field_name_arg(), char_one()}};
  call.add_source_location() = loc;
  body.insert_after(target, goto_programt::make_function_call(call, loc));
}

/// Insert `__CPROVER_set_field((unsigned char *)ptr, FIELD_NAME, 1)` after
/// \p target, for a write of unknown extent through \p pointer. Marking one
/// byte suffices: get_field of an object yields the maximum over its bytes,
/// so the object then counts as initialized.
static void insert_set_field_bytes(
  goto_programt &body,
  goto_programt::targett target,
  const exprt &pointer)
{
  insert_set_field_ptr(
    body,
    target,
    typecast_exprt::conditional_cast(
      pointer, pointer_type(unsigned_char_type())));
}

/// Append `tmp = get_field(&expr); assert(guard ==> tmp == 1);` to
/// \p checks.
static void add_check(
  goto_programt &checks,
  const source_locationt &loc,
  const symbol_exprt &expr,
  const exprt &guard,
  const std::string &comment,
  symbol_table_baset &symbol_table,
  const irep_idt &mode)
{
  const irep_idt tmp_name = "__uninit_tmp_" + std::to_string(tmp_counter++);
  auxiliary_symbolt tmp_sym{tmp_name, signed_int_type(), mode};
  tmp_sym.is_static_lifetime = false;
  tmp_sym.is_file_local = true;
  symbol_table.add(tmp_sym);
  symbol_exprt tmp_expr{tmp_name, signed_int_type()};

  checks.add(goto_programt::make_decl(tmp_expr, loc));

  code_function_callt get_call{
    tmp_expr,
    shadow_memory_builtin(CPROVER_PREFIX "get_field"),
    {address_of_exprt{expr}, field_name_arg()}};
  get_call.add_source_location() = loc;
  checks.add(goto_programt::make_function_call(get_call, loc));

  source_locationt assert_loc = loc;
  assert_loc.set_comment(comment);
  assert_loc.set_property_class("uninitialized");
  const equal_exprt initialized{tmp_expr, from_integer(1, signed_int_type())};
  checks.add(goto_programt::make_assertion(
    guard.is_true() ? exprt{initialized} : implies_exprt{guard, initialized},
    assert_loc));

  checks.add(goto_programt::make_dead(tmp_expr, loc));
}

/// The tracked locals that an expression reads, in the order of their first
/// read, each with the conditions under which it is read.
struct readst
{
  std::vector<symbol_exprt> symbols;
  std::map<irep_idt, exprt::operandst> guards;
};

/// \p guard conjoined with \p condition.
static exprt conjoin(const exprt &guard, const exprt &condition)
{
  return guard.is_true() ? condition : and_exprt{guard, condition};
}

/// Collect the reads of \p locals in \p expr into \p reads, where \p expr
/// is evaluated when \p guard holds. The operands of ?:, && and || are
/// evaluated under the conditions that select them. An address_of subtree
/// is not a read.
static void collect_reads(
  const exprt &expr,
  const exprt &guard,
  const std::set<irep_idt> &locals,
  readst &reads)
{
  if(expr.id() == ID_address_of)
    return;

  if(expr.id() == ID_symbol)
  {
    const symbol_exprt &symbol = to_symbol_expr(expr);
    if(locals.count(symbol.get_identifier()))
    {
      auto &guards = reads.guards[symbol.get_identifier()];
      if(guards.empty())
        reads.symbols.push_back(symbol);
      guards.push_back(guard);
    }
    return;
  }

  if(expr.id() == ID_if)
  {
    const if_exprt &if_expr = to_if_expr(expr);
    collect_reads(if_expr.cond(), guard, locals, reads);
    collect_reads(
      if_expr.true_case(), conjoin(guard, if_expr.cond()), locals, reads);
    collect_reads(
      if_expr.false_case(),
      conjoin(guard, boolean_negate(if_expr.cond())),
      locals,
      reads);
    return;
  }

  if(expr.id() == ID_and || expr.id() == ID_or)
  {
    // an operand is evaluated only if the preceding ones do not decide the
    // result
    exprt operand_guard = guard;
    for(const auto &op : expr.operands())
    {
      collect_reads(op, operand_guard, locals, reads);
      operand_guard =
        conjoin(operand_guard, expr.id() == ID_and ? op : boolean_negate(op));
    }
    return;
  }

  for(const auto &op : expr.operands())
    collect_reads(op, guard, locals, reads);
}

void add_uninitialized_checks_precise(
  goto_modelt &goto_model,
  message_handlert &message_handler)
{
  const namespacet ns{goto_model.symbol_table};

  // Add the shadow memory built-ins to the symbol table if not present, and
  // to the function map, which must contain every function that is called.
  // Symex executes calls of get_field and set_field itself.
  for(const auto &name :
      {CPROVER_PREFIX "field_decl_local",
       CPROVER_PREFIX "field_decl_global",
       CPROVER_PREFIX "set_field",
       CPROVER_PREFIX "get_field"})
  {
    if(!goto_model.symbol_table.has_symbol(name))
    {
      const symbol_exprt function = shadow_memory_builtin(name);
      symbolt sym{name, function.type(), ID_C};
      sym.base_name = name;
      goto_model.symbol_table.add(sym);
    }
    goto_model.goto_functions.function_map[name];
  }

  // Add empty function bodies for field_decl built-ins (symex calls them
  // as regular functions; they need a body to enter/exit).
  for(const auto &name :
      {CPROVER_PREFIX "field_decl_local", CPROVER_PREFIX "field_decl_global"})
  {
    auto &fn = goto_model.goto_functions.function_map[name];
    if(fn.body.instructions.empty())
    {
      fn.body.add(goto_programt::make_end_function());
    }
  }

  // Insert field declaration at the end of __CPROVER_initialize
  // (after global variable init, before END_FUNCTION).
  {
    auto init_it =
      goto_model.goto_functions.function_map.find(INITIALIZE_FUNCTION);
    if(init_it != goto_model.goto_functions.function_map.end())
    {
      auto &body = init_it->second.body;
      for(auto it = body.instructions.begin(); it != body.instructions.end();
          ++it)
      {
        if(it->is_end_function())
        {
          code_function_callt decl_call{
            shadow_memory_builtin(CPROVER_PREFIX "field_decl_local"),
            {field_name_arg(), char_zero()}};
          body.insert_before(
            it,
            goto_programt::make_function_call(
              decl_call, it->source_location()));
          break;
        }
      }
    }
  }

  for(auto &[fname, gf] : goto_model.goto_functions.function_map)
  {
    if(!gf.body_available())
      continue;

    // CBMC generates the entry point and the initialization function and
    // initializes every object that they declare. The objects that the
    // entry point creates for the pointer parameters of a --function entry
    // have their address taken, but are auxiliary symbols, which shadow
    // memory does not track.
    if(fname == goto_functionst::entry_point() || fname == INITIALIZE_FUNCTION)
    {
      continue;
    }

    auto &body = gf.body;
    const auto &fsym = ns.lookup(fname);

    // Run dirty analysis for this function when filtering.
    dirtyt dirty{gf};

    // Collect locals that need tracking.
    std::set<irep_idt> locals;
    for(auto it = body.instructions.begin(); it != body.instructions.end();
        ++it)
    {
      if(!it->is_decl())
        continue;
      const auto &sym = it->decl_symbol();
      if(sym.type().id() == ID_code)
        continue;
      const auto &entry = ns.lookup(sym.get_identifier());
      if(entry.is_static_lifetime)
        continue;
      // In dirty_only mode, only track address-taken variables.
      if(!dirty(sym))
        continue;
      // Skip $tmp temporaries.
      if(id2string(entry.base_name).find("$tmp") != std::string::npos)
        continue;
      auto next = std::next(it);
      if(next != body.instructions.end())
      {
        bool init_at_decl = false;
        if(
          next->is_assign() && next->assign_lhs().id() == ID_symbol &&
          to_symbol_expr(next->assign_lhs()).get_identifier() ==
            sym.get_identifier())
        {
          bool rhs_reads_self = false;
          next->assign_rhs().visit_pre(
            [&](const exprt &e)
            {
              if(
                e.id() == ID_symbol &&
                to_symbol_expr(e).get_identifier() == sym.get_identifier())
              {
                rhs_reads_self = true;
              }
            });
          if(!rhs_reads_self)
            init_at_decl = true;
        }
        if(
          next->is_function_call() && next->call_lhs().id() == ID_symbol &&
          to_symbol_expr(next->call_lhs()).get_identifier() ==
            sym.get_identifier())
        {
          init_at_decl = true;
        }
        if(init_at_decl)
          continue;
      }
      locals.insert(sym.get_identifier());
    }

    // Collect targets to avoid iterator invalidation.
    std::vector<goto_programt::targett> targets;
    for(auto it = body.instructions.begin(); it != body.instructions.end();
        ++it)
    {
      targets.push_back(it);
    }

    for(auto it : targets)
    {
      readst reads;

      if(it->is_assign())
      {
        const auto &lhs = it->assign_lhs();
        const auto &rhs = it->assign_rhs();

        collect_reads(rhs, true_exprt{}, locals, reads);

        // Set field after write to LHS.
        const exprt *cur = &lhs;
        while(cur->id() == ID_member || cur->id() == ID_index ||
              cur->id() == ID_byte_extract_little_endian ||
              cur->id() == ID_byte_extract_big_endian)
        {
          if(cur->id() == ID_member)
            cur = &to_member_expr(*cur).struct_op();
          else if(cur->id() == ID_index)
            cur = &to_index_expr(*cur).array();
          else
            cur = &to_byte_extract_expr(*cur).op();
        }

        if(cur->id() == ID_symbol)
        {
          const auto &id = to_symbol_expr(*cur).get_identifier();
          if(locals.count(id))
            insert_set_field(body, it, lhs);
        }
        else if(cur->id() == ID_dereference)
        {
          insert_set_field_ptr(body, it, to_dereference_expr(*cur).pointer());
        }
      }
      else if(it->is_function_call())
      {
        // passing &x, also as (void *)&x, is not a read of x
        for(const auto &arg : it->call_arguments())
          collect_reads(arg, true_exprt{}, locals, reads);

        if(it->call_lhs().is_not_nil() && it->call_lhs().id() == ID_symbol)
        {
          const auto &id = to_symbol_expr(it->call_lhs()).get_identifier();
          if(locals.count(id))
            insert_set_field(body, it, it->call_lhs());
        }
        else if(it->call_lhs().id() == ID_dereference)
        {
          insert_set_field_ptr(
            body, it, to_dereference_expr(it->call_lhs()).pointer());
        }

        // A function without a body may write through the pointers that it
        // is passed (as an undefined library function such as regexec
        // would): count what they point to as initialized, unless the
        // pointer is to const.
        if(it->call_function().id() == ID_symbol)
        {
          const irep_idt &callee =
            to_symbol_expr(it->call_function()).get_identifier();
          const auto callee_it =
            goto_model.goto_functions.function_map.find(callee);
          if(
            !has_prefix(id2string(callee), CPROVER_PREFIX) &&
            (callee_it == goto_model.goto_functions.function_map.end() ||
             !callee_it->second.body_available()))
          {
            const auto &parameters =
              to_code_type(it->call_function().type()).parameters();
            for(std::size_t i = 0; i < it->call_arguments().size(); ++i)
            {
              const exprt &arg = it->call_arguments()[i];
              // the declared parameter type says whether the pointer is to
              // const; arguments are not converted to it
              const typet &type =
                i < parameters.size() ? parameters[i].type() : arg.type();
              if(
                type.id() == ID_pointer &&
                !to_pointer_type(type).base_type().get_bool(ID_C_constant))
              {
                insert_set_field_bytes(body, it, arg);
              }
            }
          }
        }
      }
      else if(it->is_other())
      {
        // The library models write memory with these statements (memset,
        // memcpy, fread, __CPROVER_havoc_slice, ...), each through the
        // pointer that is its first operand.
        const auto &statement = it->get_other().get_statement();
        if(
          statement == ID_array_set || statement == ID_array_copy ||
          statement == ID_array_replace || statement == ID_havoc_object)
        {
          insert_set_field_bytes(body, it, it->get_other().op0());
        }
      }
      else if(it->is_goto())
        collect_reads(it->condition(), true_exprt{}, locals, reads);
      else if(it->is_set_return_value())
        collect_reads(it->return_value(), true_exprt{}, locals, reads);

      goto_programt checks;
      for(const auto &symbol : reads.symbols)
      {
        const auto &guards = reads.guards.at(symbol.get_identifier());
        const bool unconditional = std::any_of(
          guards.begin(),
          guards.end(),
          [](const exprt &guard) { return guard.is_true(); });
        add_check(
          checks,
          it->source_location(),
          symbol,
          unconditional ? true_exprt{} : disjunction(guards),
          "reading uninitialized local '" +
            id2string(ns.lookup(symbol.get_identifier()).base_name) + "'",
          goto_model.symbol_table,
          fsym.mode);
      }

      // Insert the checks such that jumps to the instruction reach them
      // too; the writes above were inserted after it.
      if(!checks.instructions.empty())
        body.insert_before_swap(it, checks);
    }
  }

  goto_model.goto_functions.update();
}
