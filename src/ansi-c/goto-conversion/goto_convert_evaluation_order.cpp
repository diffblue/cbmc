/*******************************************************************\

Module: Program Transformation

Author: Michael Tautschnig, Iason Marmanis

\*******************************************************************/

/// \file
/// Lowering of full expressions for --evaluation-order-strict
///
/// The C standard leaves the order of evaluation of the operands of most
/// operators, and of the arguments of a function call, unspecified (C11 6.5p3,
/// 6.5.2.2p10), and the choice need not be the same for two evaluations of the
/// same expression (C11 3.4.4). Goto conversion lowers each full expression in
/// one fixed order. With --evaluation-order-strict, it still lowers each full
/// expression in one order that the standard permits, and additionally marks
/// which evaluation each part of the lowered code belongs to and which
/// evaluations it is unordered with. instrument_evaluation_order_strict (see
/// evaluation_order_strict.h), which needs the complete program, then adds
/// the checks that no two unordered evaluations conflict; if none do on a
/// path, every order that the standard permits behaves like the one that is
/// executed.
///
/// The parts of a full expression are collected as follows:
/// - Each side effect (function call, assignment, increment or decrement) is
///   an *event*. An event executes after the events within its operands, and
///   is otherwise unordered with the other events.
/// - Each maximal side-effect-free operand that reads memory is a *read*,
///   which happens after the events whose results it uses.
/// - Sub-expressions whose evaluation the standard sequences (&&, ||, ?:, the
///   comma operator), and GCC statement expressions, are one event each,
///   within which the usual lowering applies; full expressions within them
///   are lowered as described here.
/// - The store of an assignment whose operands contain events is part of the
///   full expression, as it is sequenced after their value computations only
///   (C11 6.5.16p3).
///
/// emit_evaluation_order_region describes how events and reads are numbered
/// as evaluations. A statement expression that may jump out of the full
/// expression (by return, goto, or a break or continue whose target is
/// outside of it) would leave the evaluations unfinished: a full expression
/// that contains one and has evaluations that may conflict fails a property
/// of class `evaluation-order` instead of being checked.

#include "goto_convert_class.h"

#include <util/arith_tools.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/pointer_expr.h>
#include <util/prefix.h>
#include <util/std_expr.h>
#include <util/symbol.h>
#include <util/symbol_table_base.h>

#include "destructor.h"

#include <cstdint>
#include <optional>
#include <set>
#include <utility>

/// The events of a sub-expression, and its reads that are not yet known to
/// be consumed by an event.
struct goto_convertt::evaluation_order_subtreet
{
  std::set<std::size_t> events;
  std::vector<std::size_t> pending_reads;

  /// Add the events and pending reads of \p other to this subtree.
  void add(evaluation_order_subtreet &&other)
  {
    events.insert(other.events.begin(), other.events.end());
    pending_reads.insert(
      pending_reads.end(),
      other.pending_reads.begin(),
      other.pending_reads.end());
  }
};

/// Returns true if \p expr reads memory other than the \p temporaries
/// introduced while lowering the current full expression.
static bool reads_memory(
  const exprt &expr,
  const std::unordered_set<irep_idt> &temporaries);

/// Returns true if computing the address of \p object reads memory other
/// than the \p temporaries introduced while lowering the current full
/// expression.
static bool address_reads_memory(
  const exprt &object,
  const std::unordered_set<irep_idt> &temporaries)
{
  if(object.id() == ID_index)
  {
    const index_exprt &index_expr = to_index_expr(object);
    return address_reads_memory(index_expr.array(), temporaries) ||
           reads_memory(index_expr.index(), temporaries);
  }
  else if(object.id() == ID_member)
  {
    return address_reads_memory(to_member_expr(object).compound(), temporaries);
  }
  else if(object.id() == ID_dereference)
    return reads_memory(to_dereference_expr(object).pointer(), temporaries);
  else if(object.id() == ID_typecast)
    return address_reads_memory(to_typecast_expr(object).op(), temporaries);
  else if(
    object.id() == ID_symbol || object.is_constant() ||
    object.id() == ID_string_constant)
  {
    return false;
  }
  else
    return reads_memory(object, temporaries);
}

static bool
reads_memory(const exprt &expr, const std::unordered_set<irep_idt> &temporaries)
{
  if(expr.id() == ID_symbol)
  {
    return expr.type().id() != ID_code &&
           temporaries.find(to_symbol_expr(expr).identifier()) ==
             temporaries.end();
  }
  else if(expr.id() == ID_dereference)
    return true;
  else if(expr.id() == ID_address_of)
  {
    return address_reads_memory(to_address_of_expr(expr).object(), temporaries);
  }

  for(const auto &op : expr.operands())
  {
    if(reads_memory(op, temporaries))
      return true;
  }

  return false;
}

/// The events and reads of one full expression.
struct goto_convertt::evaluation_order_regiont
{
  struct eventt
  {
    /// The lowering of the event.
    goto_programt code;
    /// The events that must execute before this one as they are part of its
    /// operands; transitively closed.
    std::set<std::size_t> predecessors;
    /// Whether the event is a function call (or the assignment of the result
    /// of one), whose body executes after all evaluations within its operands
    /// and does not interleave with other evaluations (C11 6.5.2.2p10).
    bool is_call = false;
    /// Whether the event is a sub-expression whose evaluation the standard
    /// sequences (&&, ||, ?:, comma), or a statement expression, lowered as a
    /// whole.
    bool is_whole = false;
  };

  struct readt
  {
    /// The side-effect-free expression that reads memory.
    exprt expr;
    /// The events whose results the read uses, which hence must execute
    /// before it.
    std::set<std::size_t> dependencies;
    /// The event that the read is an operand of, if any; otherwise its value
    /// is part of the value of the full expression.
    std::optional<std::size_t> consumer;
  };

  std::vector<eventt> events;
  std::vector<readt> reads;
  std::list<irep_idt> temporaries;
  std::unordered_set<irep_idt> temporary_identifiers;
  /// Whether one of the events contains a statement expression that may jump
  /// out of the full expression.
  bool may_jump_out = false;

  /// Returns true if \p expr is a read: a side-effect-free expression that
  /// reads memory that may be modified by the events of the full expression.
  /// Values are not compared, so any type will do; volatile reads are
  /// checked as writes (see evaluation_order_strict.h).
  bool is_read(const exprt &expr) const
  {
    const irep_idt &type_id = expr.type().id();
    return type_id != ID_code && type_id != ID_empty &&
           !has_subexpr(expr, ID_side_effect) &&
           reads_memory(expr, temporary_identifiers);
  }

  /// Record the read \p expr, which uses the results of the events
  /// \p dependencies, as a pending read of \p subtree.
  void add_read(
    exprt expr,
    std::set<std::size_t> dependencies,
    evaluation_order_subtreet &subtree)
  {
    subtree.pending_reads.push_back(reads.size());
    reads.push_back({std::move(expr), std::move(dependencies), {}});
  }
};

/// Returns true if \p expr is lowered as a whole by `clean_expr` also with
/// --evaluation-order-strict: either the standard sequences the evaluation of
/// its operands, or it is an address computation or a statement expression.
static bool is_lowered_as_a_whole(const exprt &expr)
{
  if(
    expr.id() == ID_and || expr.id() == ID_or || expr.id() == ID_implies ||
    expr.id() == ID_if || expr.id() == ID_comma || expr.id() == ID_forall ||
    expr.id() == ID_exists || expr.id() == ID_address_of)
  {
    return true;
  }

  if(expr.id() == ID_side_effect)
  {
    const irep_idt &statement = to_side_effect_expr(expr).get_statement();
    return statement == ID_gcc_conditional_expression ||
           statement == ID_statement_expression;
  }

  return false;
}

/// Returns true if executing \p expr, which is part of the code of a
/// statement expression that defines the \p labels, may jump to a point
/// outside of that statement expression: by return, by a goto to a label
/// that the statement expression does not define, by a computed goto, or by
/// a break or continue whose loop or switch statement encloses the statement
/// expression. \p in_loop and \p in_switch say whether \p expr is within a
/// loop or switch statement of the statement expression.
static bool may_jump_out(
  const exprt &expr,
  const std::set<irep_idt> &labels,
  bool in_loop,
  bool in_switch)
{
  if(expr.id() == ID_code)
  {
    const codet &code = to_code(expr);
    const irep_idt &statement = code.get_statement();
    if(statement == ID_return || statement == ID_gcc_computed_goto)
      return true;
    else if(statement == ID_goto)
      return labels.count(to_code_goto(code).get_destination()) == 0;
    else if(statement == ID_break)
      return !in_loop && !in_switch;
    else if(statement == ID_continue)
      return !in_loop;
    else if(
      statement == ID_while || statement == ID_dowhile || statement == ID_for ||
      statement == ID_switch)
    {
      // the body is the last operand
      const auto &operands = code.operands();
      for(std::size_t i = 0; i + 1 < operands.size(); ++i)
      {
        if(may_jump_out(operands[i], labels, in_loop, in_switch))
          return true;
      }
      return !operands.empty() && may_jump_out(
                                    operands.back(),
                                    labels,
                                    in_loop || statement != ID_switch,
                                    in_switch || statement == ID_switch);
    }
  }

  for(const auto &op : expr.operands())
  {
    if(may_jump_out(op, labels, in_loop, in_switch))
      return true;
  }
  return false;
}

/// Returns true if \p expr contains a statement expression that may jump
/// out of \p expr (see may_jump_out).
static bool may_jump_out_of_statement_expression(const exprt &expr)
{
  if(
    expr.id() == ID_side_effect &&
    to_side_effect_expr(expr).get_statement() == ID_statement_expression)
  {
    std::set<irep_idt> labels;
    expr.visit_pre(
      [&labels](const exprt &e)
      {
        if(e.id() == ID_code && to_code(e).get_statement() == ID_label)
          labels.insert(to_code_label(to_code(e)).get_label());
      });
    return may_jump_out(expr, labels, false, false);
  }

  for(const auto &op : expr.operands())
  {
    if(may_jump_out_of_statement_expression(op))
      return true;
  }
  return false;
}

/// Returns true if \p expr contains a side effect that results in an event,
/// i.e., a side effect other than a nondeterministic choice.
static bool has_event(const exprt &expr)
{
  return has_subexpr(
    expr,
    [](const exprt &e)
    {
      if(e.id() != ID_side_effect)
        return e.id() == ID_comma || e.id() == ID_compound_literal;
      const irep_idt &statement = to_side_effect_expr(e).get_statement();
      return statement != ID_nondet && statement != ID_skip;
    });
}

/// Returns true if --evaluation-order-strict applies to expressions in
/// \p mode at the location of \p expr. The models of the built-in library are
/// not checked.
bool goto_convertt::evaluation_order_enabled(
  const exprt &expr,
  const irep_idt &mode) const
{
  if(
    !config.ansi_c.evaluation_order_strict || mode != ID_C ||
    evaluation_order_suspended)
  {
    return false;
  }

  const std::string &file = id2string(expr.find_source_location().get_file());
  return !has_prefix(file, "<builtin-library") &&
         !has_prefix(file, "<built-in-");
}

/// Returns true if the full expression \p expr is to be lowered by
/// \ref goto_convertt::clean_expr_evaluation_order.
bool goto_convertt::use_evaluation_order(
  const exprt &expr,
  const irep_idt &mode) const
{
  return needs_cleaning(expr) && !is_lowered_as_a_whole(expr) &&
         evaluation_order_enabled(expr, mode);
}

/// Returns true if the operands of a call of \p function with \p arguments
/// are to be lowered by \ref
/// goto_convertt::clean_function_call_operands_evaluation_order.
bool goto_convertt::use_evaluation_order(
  const exprt &function,
  const exprt::operandst &arguments,
  const irep_idt &mode) const
{
  if(!evaluation_order_enabled(function, mode))
    return false;

  bool needs_cleaning_any = needs_cleaning(function);
  for(const auto &argument : arguments)
    needs_cleaning_any = needs_cleaning_any || needs_cleaning(argument);

  return needs_cleaning_any;
}

/// Returns true if the assignment \p code is to be lowered by \ref
/// goto_convertt::convert_assign_evaluation_order. The store is an evaluation
/// that may conflict with the side effects within the operands (as in
/// i = i++), as it is sequenced after their value computations only
/// (C11 6.5.16p3).
bool goto_convertt::use_evaluation_order(
  const code_assignt &code,
  const irep_idt &mode) const
{
  return evaluation_order_enabled(code, mode) &&
         (has_event(code.lhs()) || has_event(code.rhs()));
}

/// Lower the full expression \p expr for --evaluation-order-strict.
/// \param expr: expression to lower; replaced by its side-effect-free
///   residual
/// \param mode: language mode
/// \param result_is_used: whether the value of \p expr is used
/// \return the lowering and the temporaries introduced
goto_convertt::clean_expr_resultt goto_convertt::clean_expr_evaluation_order(
  exprt &expr,
  const irep_idt &mode,
  bool result_is_used)
{
  const source_locationt source_location = expr.find_source_location();

  evaluation_order_regiont region;
  evaluation_order_subtreet subtree;
  collect_evaluation_order(expr, mode, result_is_used, region, subtree);

  return emit_evaluation_order_region(region, source_location, mode);
}

/// Lower the function operand and the arguments of a function call for
/// --evaluation-order-strict. The reads among them are consumed by the call.
goto_convertt::clean_expr_resultt
goto_convertt::clean_function_call_operands_evaluation_order(
  exprt &function,
  exprt::operandst &arguments,
  const irep_idt &mode)
{
  const source_locationt source_location = function.find_source_location();

  evaluation_order_regiont region;
  evaluation_order_subtreet subtree;

  collect_evaluation_order_call_operands(
    function, arguments, mode, region, subtree);

  return emit_evaluation_order_region(region, source_location, mode);
}

/// Lower the assignment \p code for --evaluation-order-strict, treating it as
/// one full expression.
void goto_convertt::convert_assign_evaluation_order(
  const code_assignt &code,
  goto_programt &dest,
  const irep_idt &mode)
{
  exprt assignment =
    side_effect_expr_assignt{code.lhs(), code.rhs(), code.source_location()};

  clean_expr_resultt side_effects =
    clean_expr_evaluation_order(assignment, mode, false);
  dest.destructive_append(side_effects.side_effects);
  destruct_locals(side_effects.temporaries, dest, ns);
}

/// Collect the events and reads of \p expr, which needs cleaning, into
/// \p region, lowering the side effects of \p expr.
/// \param expr: expression to lower; replaced by its side-effect-free
///   residual
/// \param mode: language mode
/// \param result_is_used: whether the value of \p expr is used
/// \param region: the events and reads of the full expression
/// \param [out] subtree: the events and pending reads of \p expr are added
///   to this
void goto_convertt::collect_evaluation_order(
  exprt &expr,
  const irep_idt &mode,
  bool result_is_used,
  evaluation_order_regiont &region,
  evaluation_order_subtreet &subtree)
{
  PRECONDITION(needs_cleaning(expr));

  if(is_lowered_as_a_whole(expr))
  {
    if(may_jump_out_of_statement_expression(expr))
      region.may_jump_out = true;

    evaluation_order_subtreet whole;
    add_evaluation_order_event(
      clean_expr(expr, mode, result_is_used), region, {}, whole);
    for(const std::size_t event : whole.events)
      region.events[event].is_whole = true;

    // The value of the expression may read memory (e.g., the last operand
    // of a comma expression), which happens after the event.
    if(!whole.events.empty() && region.is_read(expr))
      region.add_read(expr, whole.events, whole);

    subtree.add(std::move(whole));
    return;
  }

  if(expr.id() == ID_typecast)
  {
    exprt &op = to_typecast_expr(expr).op();
    collect_evaluation_order(op, mode, result_is_used, region, subtree);
    if(op.is_nil())
      expr.make_nil();
    return;
  }

  evaluation_order_subtreet operands;

  if(expr.id() == ID_side_effect)
  {
    side_effect_exprt &side_effect = to_side_effect_expr(expr);
    const irep_idt &statement = side_effect.get_statement();
    bool is_call = statement == ID_function_call;

    if(statement == ID_function_call)
    {
      collect_evaluation_order_call_operands(
        to_side_effect_expr_function_call(side_effect).function(),
        to_side_effect_expr_function_call(side_effect).arguments(),
        mode,
        region,
        operands);
    }
    else if(
      statement == ID_assign || statement == ID_assign_plus ||
      statement == ID_assign_minus || statement == ID_assign_mult ||
      statement == ID_assign_div || statement == ID_assign_bitor ||
      statement == ID_assign_bitxor || statement == ID_assign_bitand ||
      statement == ID_assign_lshr || statement == ID_assign_ashr ||
      statement == ID_assign_shl || statement == ID_assign_mod)
    {
      PRECONDITION(side_effect.operands().size() == 2);
      exprt &lhs = side_effect.operands()[0];
      exprt &rhs = side_effect.operands()[1];
      collect_evaluation_order_lvalue(lhs, mode, region, operands);
      // compound assignments read the left-hand side
      if(statement != ID_assign && !needs_cleaning(lhs) && region.is_read(lhs))
        region.add_read(lhs, {}, operands);
      if(
        statement == ID_assign && rhs.id() == ID_side_effect &&
        to_side_effect_expr(rhs).get_statement() == ID_function_call &&
        operands.events.empty() &&
        !address_reads_memory(lhs, region.temporary_identifiers))
      {
        // clean_expr assigns the result of the call directly, which makes
        // the call part of the assignment's event; this is only done when
        // the left-hand side has no side effects, which would otherwise be
        // ordered before the call (as in a[f()] = g()), and computing its
        // address reads no memory, which the call could otherwise modify
        is_call = true;
        collect_evaluation_order_call_operands(
          to_side_effect_expr_function_call(rhs).function(),
          to_side_effect_expr_function_call(rhs).arguments(),
          mode,
          region,
          operands);
      }
      else
        collect_evaluation_order_operand(rhs, mode, region, operands);
    }
    else if(
      statement == ID_postincrement || statement == ID_postdecrement ||
      statement == ID_preincrement || statement == ID_predecrement)
    {
      PRECONDITION(side_effect.operands().size() == 1);
      exprt &op = side_effect.operands()[0];
      collect_evaluation_order_lvalue(op, mode, region, operands);
      if(!needs_cleaning(op) && region.is_read(op))
        region.add_read(op, {}, operands);
    }
    else
    {
      Forall_operands(it, side_effect)
        collect_evaluation_order_operand(*it, mode, region, operands);
    }

    // All operands are now free of side effects: lower the side effect itself
    // as clean_expr does without --evaluation-order-strict.
    clean_expr_resultt lowered;
    {
      const bool suspended = std::exchange(evaluation_order_suspended, true);
      lowered = clean_expr(expr, mode, result_is_used);
      evaluation_order_suspended = suspended;
    }

    // The value of an assignment, or of a pre-increment or pre-decrement, is
    // the value stored (C11 6.5.16p3), which the lowering otherwise re-reads
    // from the left-hand side after all events have executed. Record it as
    // part of the event so that other events cannot affect it.
    for(const auto &identifier : lowered.temporaries)
      region.temporary_identifiers.insert(identifier);
    if(result_is_used && expr.is_not_nil() && region.is_read(expr))
    {
      lowered.add_temporary(make_temp_symbol(
        expr, "eval_order_result", lowered.side_effects, mode));
    }

    add_evaluation_order_event(
      std::move(lowered), region, std::move(operands), subtree, is_call);
    return;
  }

  Forall_operands(it, expr)
    collect_evaluation_order_operand(*it, mode, region, operands);

  if(expr.id() == ID_compound_literal)
  {
    // This is simply replaced by the literal, as in clean_expr.
    DATA_INVARIANT(
      expr.operands().size() == 1, "ID_compound_literal has a single operand");
    expr = to_unary_expr(expr).op();
  }
  else if(
    (expr.id() == ID_index || expr.id() == ID_dereference ||
     expr.id() == ID_member) &&
    !operands.events.empty() && region.is_read(expr))
  {
    // A read of memory whose address depends on the results of events, as
    // in a[i++] or *f().
    region.add_read(expr, operands.events, operands);
  }

  subtree.add(std::move(operands));
}

/// Collect the events and reads of the \p function operand and of the
/// \p arguments of a function call, which are evaluated in an unspecified
/// order.
void goto_convertt::collect_evaluation_order_call_operands(
  exprt &function,
  exprt::operandst &arguments,
  const irep_idt &mode,
  evaluation_order_regiont &region,
  evaluation_order_subtreet &subtree)
{
  if(function.id() == ID_dereference)
  {
    collect_evaluation_order_operand(
      to_dereference_expr(function).pointer(), mode, region, subtree);
  }
  else if(needs_cleaning(function))
    collect_evaluation_order(function, mode, true, region, subtree);

  for(auto &argument : arguments)
    collect_evaluation_order_operand(argument, mode, region, subtree);
}

/// Collect the events and reads of \p operand, which is evaluated as an
/// operand of an expression that needs cleaning.
void goto_convertt::collect_evaluation_order_operand(
  exprt &operand,
  const irep_idt &mode,
  evaluation_order_regiont &region,
  evaluation_order_subtreet &subtree)
{
  if(needs_cleaning(operand))
    collect_evaluation_order(operand, mode, true, region, subtree);
  else if(region.is_read(operand))
    region.add_read(operand, {}, subtree);
}

/// Collect the events and reads of the address computation of the lvalue
/// \p lvalue.
void goto_convertt::collect_evaluation_order_lvalue(
  exprt &lvalue,
  const irep_idt &mode,
  evaluation_order_regiont &region,
  evaluation_order_subtreet &subtree)
{
  if(lvalue.id() == ID_index)
  {
    index_exprt &index_expr = to_index_expr(lvalue);
    collect_evaluation_order_lvalue(index_expr.array(), mode, region, subtree);
    collect_evaluation_order_operand(index_expr.index(), mode, region, subtree);
  }
  else if(lvalue.id() == ID_dereference)
  {
    collect_evaluation_order_operand(
      to_dereference_expr(lvalue).pointer(), mode, region, subtree);
  }
  else if(lvalue.id() == ID_member)
  {
    collect_evaluation_order_lvalue(
      to_member_expr(lvalue).compound(), mode, region, subtree);
  }
  else if(lvalue.id() == ID_typecast)
  {
    collect_evaluation_order_lvalue(
      to_typecast_expr(lvalue).op(), mode, region, subtree);
  }
  else if(needs_cleaning(lvalue))
    collect_evaluation_order(lvalue, mode, true, region, subtree);
}

/// Record the lowering \p lowered of a side effect as an event of \p region
/// that executes after the events of its \p operands, which consumes the
/// pending reads of its \p operands.
void goto_convertt::add_evaluation_order_event(
  clean_expr_resultt &&lowered,
  evaluation_order_regiont &region,
  evaluation_order_subtreet &&operands,
  evaluation_order_subtreet &subtree,
  bool is_call)
{
  for(const auto &identifier : lowered.temporaries)
    region.temporary_identifiers.insert(identifier);
  region.temporaries.splice(region.temporaries.begin(), lowered.temporaries);

  if(lowered.side_effects.instructions.empty())
  {
    // e.g., a nondeterministic choice
    subtree.add(std::move(operands));
    return;
  }

  const std::size_t event = region.events.size();
  for(const std::size_t read : operands.pending_reads)
    region.reads[read].consumer = event;

  region.events.push_back(
    {std::move(lowered.side_effects), operands.events, is_call});

  subtree.events.insert(operands.events.begin(), operands.events.end());
  subtree.events.insert(event);
}

/// Returns the marker function `__CPROVER_evaluation_order_<name>` with
/// \p number_of_arguments arguments of type \p argument_type, adding its
/// declaration to \p symbol_table on first use.
/// instrument_evaluation_order_strict (see evaluation_order_strict.h)
/// replaces calls of the markers by ghost code, or leaves them for symex to
/// interpret (see goto-symex/symex_evaluation_order.h).
static symbol_exprt evaluation_order_marker(
  symbol_table_baset &symbol_table,
  const std::string &name,
  std::size_t number_of_arguments,
  const typet &argument_type)
{
  const irep_idt identifier = CPROVER_PREFIX "evaluation_order_" + name;
  if(const symbolt *symbol = symbol_table.lookup(identifier))
    return symbol->symbol_expr();

  code_typet::parameterst parameters;
  for(std::size_t i = 0; i < number_of_arguments; ++i)
    parameters.emplace_back(argument_type);
  symbolt symbol{identifier, code_typet{parameters, empty_typet{}}, ID_C};
  symbol.base_name = identifier;
  symbol.pretty_name = identifier;
  symbol.location.set_file("<built-in-additions>");
  symbol_table.add(symbol);
  return symbol.symbol_expr();
}

/// Emit the events of \p region in one order that respects their
/// dependencies, marking which evaluation each part of the code belongs to
/// and which evaluations it is unordered with.
///
/// Evaluations are numbered as follows. A function call is one evaluation,
/// as its body does not interleave with other evaluations, and everything
/// within its operands, side effects included, is sequenced before it (C11
/// 6.5.2.2p10). Any other event is split into its value computation, which
/// performs its reads, and its side effect, which performs its writes: the
/// value of an assignment or an increment is available before its side
/// effect has happened, so the side effect is not sequenced before the
/// enclosing expression (C11 6.5p1, 6.5.16p3; this makes i = i++ a
/// conflict). Each read (see evaluation_order_regiont::readt) is one
/// evaluation, sequenced after the events whose values it uses. Reads are
/// additionally evaluated into a temporary at the point at which they could
/// first happen, which records their accesses; the lowering of their
/// consumer then reads them again, which can only find conflicts that the
/// first evaluation finds as well.
goto_convertt::clean_expr_resultt goto_convertt::emit_evaluation_order_region(
  evaluation_order_regiont &region,
  const source_locationt &source_location,
  const irep_idt &mode)
{
  clean_expr_resultt result;
  result.temporaries.splice(result.temporaries.begin(), region.temporaries);

  auto &events = region.events;
  auto &reads = region.reads;
  const std::size_t n = events.size();
  if(n == 0)
    return result;

  goto_programt &dest = result.side_effects;

  std::vector<std::size_t> value_node(n), effect_node(n);
  std::vector<std::size_t> read_node(reads.size());
  std::size_t number_of_nodes = 0;
  for(std::size_t e = 0; e < n; ++e)
  {
    value_node[e] = number_of_nodes++;
    effect_node[e] = events[e].is_call ? value_node[e] : number_of_nodes++;
  }
  for(std::size_t r = 0; r < reads.size(); ++r)
    read_node[r] = number_of_nodes++;

  std::vector<std::vector<std::size_t>> reads_of(n);
  for(std::size_t r = 0; r < reads.size(); ++r)
  {
    if(reads[r].consumer.has_value())
      reads_of[*reads[r].consumer].push_back(r);
  }

  // before[x]: the evaluations sequenced before evaluation x (transitively
  // closed); value_ready[e]: those sequenced before the value of event e is
  // available. Events are numbered in post-order, so the operands of an
  // event come first.
  std::vector<std::set<std::size_t>> before(number_of_nodes);
  std::vector<std::set<std::size_t>> value_ready(n);

  // A read that depends on an event lowered as a whole is the value of that
  // event's last operand, which is evaluated after the earlier operands and
  // their side effects.
  const auto read_before = [&](std::size_t r)
  {
    std::set<std::size_t> sequenced;
    for(const std::size_t dependency : reads[r].dependencies)
    {
      sequenced.insert(
        value_ready[dependency].begin(), value_ready[dependency].end());
      if(events[dependency].is_whole)
      {
        const std::size_t effect = effect_node[dependency];
        sequenced.insert(effect);
        sequenced.insert(before[effect].begin(), before[effect].end());
      }
    }
    return sequenced;
  };

  for(std::size_t e = 0; e < n; ++e)
  {
    std::set<std::size_t> operands;
    for(const std::size_t r : reads_of[e])
    {
      const auto r_before = read_before(r);
      operands.insert(r_before.begin(), r_before.end());
      operands.insert(read_node[r]);
    }

    if(events[e].is_call)
    {
      for(const std::size_t predecessor : events[e].predecessors)
      {
        for(const std::size_t node :
            {value_node[predecessor], effect_node[predecessor]})
        {
          operands.insert(node);
          operands.insert(before[node].begin(), before[node].end());
        }
      }
      before[value_node[e]] = operands;
      value_ready[e] = std::move(operands);
      value_ready[e].insert(value_node[e]);
    }
    else
    {
      for(const std::size_t predecessor : events[e].predecessors)
      {
        operands.insert(
          value_ready[predecessor].begin(), value_ready[predecessor].end());
      }
      before[value_node[e]] = operands;
      operands.insert(value_node[e]);
      before[effect_node[e]] = operands;
      value_ready[e] = std::move(operands);
    }
  }
  for(std::size_t r = 0; r < reads.size(); ++r)
    before[read_node[r]] = read_before(r);

  const auto unordered = [&before](std::size_t x, std::size_t y)
  { return x != y && before[x].count(y) == 0 && before[y].count(x) == 0; };

  // Only evaluations that may write memory or end the execution can be in
  // conflict: side effects, calls, and reads of volatile objects. Value
  // computations and other reads only read memory.
  std::vector<bool> may_write(number_of_nodes, false);
  for(std::size_t e = 0; e < n; ++e)
    may_write[effect_node[e]] = true;
  for(std::size_t r = 0; r < reads.size(); ++r)
  {
    may_write[read_node[r]] = has_subexpr(
      reads[r].expr,
      [](const exprt &e) { return e.type().get_bool(ID_C_volatile); });
  }

  bool may_conflict = false;
  for(std::size_t x = 0; x < number_of_nodes && !may_conflict; ++x)
  {
    if(!may_write[x])
      continue;
    for(std::size_t y = 0; y < number_of_nodes; ++y)
    {
      if(unordered(x, y))
      {
        may_conflict = true;
        break;
      }
    }
  }

  if(!may_conflict)
  {
    for(auto &event : events)
      dest.destructive_append(event.code);
    return result;
  }

  constexpr std::size_t mask_width = 64;
  const unsignedbv_typet mask_type{mask_width};

  // Not supported: report it rather than check fewer evaluations.
  const auto unsupported = [&](const std::string &comment)
  {
    source_locationt annotated_location = source_location;
    annotated_location.set_property_class("evaluation-order");
    annotated_location.set_comment(comment);
    dest.add(goto_programt::make_assertion(false_exprt{}, annotated_location));
    for(auto &event : events)
      dest.destructive_append(event.code);
    return std::move(result);
  };

  if(number_of_nodes > mask_width)
  {
    return unsupported(
      "expression has at most " + std::to_string(mask_width) +
      " evaluations whose order is checked by --evaluation-order-strict");
  }

  // A jump out of the expression would skip the end of its evaluations.
  if(region.may_jump_out)
  {
    return unsupported(
      "expression with unordered evaluations has no statement expression "
      "that may jump out of it, as --evaluation-order-strict requires");
  }

  // Reading a variable that is not volatile can neither fail a check nor
  // change the state, so ending the execution before such a read hides
  // nothing.
  const auto reads_variable_only = [](const exprt &expr)
  {
    if(has_subexpr(
         expr, [](const exprt &e) { return e.type().get_bool(ID_C_volatile); }))
    {
      return false;
    }
    const exprt *e = &expr;
    while(e->id() == ID_member || e->id() == ID_typecast)
      e = &to_unary_expr(*e).op();
    return e->id() == ID_symbol;
  };
  std::vector<bool> observable(number_of_nodes, true);
  for(std::size_t r = 0; r < reads.size(); ++r)
    observable[read_node[r]] = !reads_variable_only(reads[r].expr);

  const auto bit = [](std::size_t x) { return std::uint64_t{1} << x; };
  std::vector<std::uint64_t> before_mask(number_of_nodes, 0);
  // the evaluations unordered with each one that may fail a check or change
  // the state, for the check that no evaluation ends the execution while
  // they are pending
  std::vector<std::uint64_t> unordered_mask(number_of_nodes, 0);
  for(std::size_t x = 0; x < number_of_nodes; ++x)
  {
    for(const std::size_t y : before[x])
      before_mask[x] |= bit(y);
    for(std::size_t y = 0; y < number_of_nodes; ++y)
    {
      if(unordered(x, y) && observable[y])
        unordered_mask[x] |= bit(y);
    }
  }

  const symbol_exprt begin_marker =
    evaluation_order_marker(symbol_table, "begin", 0, mask_type);
  const symbol_exprt node_marker =
    evaluation_order_marker(symbol_table, "node", 5, mask_type);
  const symbol_exprt end_marker =
    evaluation_order_marker(symbol_table, "end", 0, mask_type);

  // The marker of an evaluation: the evaluation that its reads and its
  // writes are attributed to, the evaluations that are not in conflict with
  // them (as they are sequenced before them, or are part of the same event),
  // and the evaluations unordered with it.
  const auto emit_node = [&](
                           std::size_t read_tag,
                           std::uint64_t read_ordered,
                           std::size_t write_tag,
                           std::uint64_t write_ordered,
                           std::uint64_t unordered_with)
  {
    dest.add(goto_programt::make_function_call(
      nil_exprt{},
      node_marker,
      {from_integer(bit(read_tag), mask_type),
       from_integer(read_ordered, mask_type),
       from_integer(bit(write_tag), mask_type),
       from_integer(write_ordered, mask_type),
       from_integer(unordered_with, mask_type)},
      source_location));
  };

  const auto emit_read = [&](std::size_t r)
  {
    const std::size_t x = read_node[r];
    emit_node(
      x,
      before_mask[x] | bit(x),
      x,
      before_mask[x] | bit(x),
      unordered_mask[x]);
    const symbolt &value = new_tmp_symbol(
      reads[r].expr.type(), "eval_order_read", dest, source_location, mode);
    result.add_temporary(value.name);
    // The read is checked where its consumer evaluates it again, which yields
    // the same value unless a conflict is reported.
    source_locationt read_location = source_location;
    for(const char *check :
        {"bounds-check",
         "pointer-check",
         "div-by-zero-check",
         "float-div-by-zero-check",
         "enum-range-check",
         "signed-overflow-check",
         "unsigned-overflow-check",
         "pointer-overflow-check",
         "conversion-check",
         "undefined-shift-check",
         "float-overflow-check",
         "nan-check",
         "pointer-primitive-check"})
    {
      read_location.add_pragma(std::string{"disable:"} + check);
    }
    dest.add(goto_programt::make_assignment(
      value.symbol_expr(), reads[r].expr, read_location));
  };

  dest.add(goto_programt::make_function_call(
    nil_exprt{}, begin_marker, {}, source_location));

  for(std::size_t r = 0; r < reads.size(); ++r)
  {
    if(reads[r].dependencies.empty())
      emit_read(r);
  }

  for(std::size_t e = 0; e < n; ++e)
  {
    const std::size_t v = value_node[e], s = effect_node[e];
    const std::uint64_t same_event = bit(v) | bit(s);
    emit_node(
      v,
      before_mask[v] | same_event,
      s,
      before_mask[s] | same_event,
      (unordered_mask[v] | unordered_mask[s]) & ~same_event);
    dest.destructive_append(events[e].code);

    for(std::size_t r = 0; r < reads.size(); ++r)
    {
      if(!reads[r].dependencies.empty() && *reads[r].dependencies.rbegin() == e)
      {
        emit_read(r);
      }
    }
  }

  dest.add(goto_programt::make_function_call(
    nil_exprt{}, end_marker, {}, source_location));

  return result;
}
