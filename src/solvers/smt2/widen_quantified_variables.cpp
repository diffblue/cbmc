/*******************************************************************\

Module: Widening of quantified variables used as array indices

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Widening of quantified variables used as array indices

#include "widen_quantified_variables.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/invariant.h>
#include <util/mathematical_expr.h>
#include <util/std_expr.h>

#include <algorithm>
#include <string>
#include <unordered_map>
#include <unordered_set>

/// \return true iff \p type is a signed or unsigned bit-vector type
static bool is_integer_bv(const typet &type)
{
  return type.id() == ID_signedbv || type.id() == ID_unsignedbv;
}

/// \return true iff \p expr is the symbol \p var
static bool is_variable(const exprt &expr, const symbol_exprt &var)
{
  return expr.id() == ID_symbol &&
         to_symbol_expr(expr).get_identifier() == var.get_identifier();
}

/// \return true iff \p binding binds a variable with the name of \p var
static bool binds(const binding_exprt &binding, const symbol_exprt &var)
{
  const auto &variables = binding.variables();
  return std::any_of(
    variables.begin(),
    variables.end(),
    [&var](const symbol_exprt &variable)
    { return variable.get_identifier() == var.get_identifier(); });
}

/// Decide whether \p expr is a chain `(T1)(T2)...(Tn)var` (n >= 0) of casts
/// to signed or unsigned bit-vector types in which each `Ti` is at least
/// \p width bits wide or can represent every value of the type of \p var.
/// Such a chain is congruent to \p var modulo 2 to the power of \p width, so
/// the chain and \p var are equal when cast to an integer type of that width.
/// Proof, by induction from the innermost cast: a cast reduces its operand
/// modulo 2 to the power of its width. A cast that is at least \p width bits
/// wide keeps the operand modulo 2 to the power of \p width. A cast to a
/// narrower type that can represent every value of \p var reduces an operand
/// congruent to \p var modulo its own width to \p var itself.
/// \param expr: expression to check
/// \param var: the quantified variable
/// \param width: the width modulo whose power of 2 the chain must be
///   congruent to \p var
/// \return true iff \p expr is such a chain
static bool is_congruent_cast_chain(
  const exprt &expr,
  const symbol_exprt &var,
  std::size_t width)
{
  const auto &var_type = to_integer_bitvector_type(var.type());
  const exprt *e = &expr;
  while(e->id() == ID_typecast && is_integer_bv(e->type()))
  {
    const auto &cast_type = to_integer_bitvector_type(e->type());
    const bool represents_var_type =
      cast_type.smallest() <= var_type.smallest() &&
      cast_type.largest() >= var_type.largest();
    if(cast_type.get_width() < width && !represents_var_type)
      return false;
    e = &to_typecast_expr(*e).op();
  }
  return is_variable(*e, var);
}

/// Decide whether \p index_expr reads an array at an index that, cast to
/// the index type (as smt2_convt::convert_index does), equals \p var cast to
/// the index type. This is the case if the index type is a signed or
/// unsigned bit-vector type and the index is \p var or a cast chain of \p var
/// that \ref is_congruent_cast_chain accepts for the width of the index type.
/// For example, `a[(signed long)(unsigned long)x]` with a 32-bit `x` and a
/// 64-bit index type, but not `a[(signed long)(unsigned char)x]`.
/// \param index_expr: the array read
/// \param var: the quantified variable
/// \return the width of the index type if so, an empty optional otherwise
static std::optional<std::size_t>
widened_index_width(const index_exprt &index_expr, const symbol_exprt &var)
{
  const typet &array_type = index_expr.array().type();
  if(array_type.id() != ID_array)
    return {};
  const typet index_type = to_array_type(array_type).index_type();
  if(!is_integer_bv(index_type))
    return {};
  const std::size_t index_width = to_bitvector_type(index_type).get_width();
  if(!is_congruent_cast_chain(index_expr.index(), var, index_width))
    return {};
  return index_width;
}

/// Raise \p width to the width that \ref widened_index_width returns for
/// any array read in \p expr where \p var is free, if that is larger.
/// \param expr: expression to search
/// \param var: the quantified variable
/// \param [in,out] width: the widest index width found so far
static void widest_index_width(
  const exprt &expr,
  const symbol_exprt &var,
  std::size_t &width)
{
  if(can_cast_expr<binding_exprt>(expr))
  {
    const auto &binding = to_binding_expr(expr);
    if(!binds(binding, var))
      widest_index_width(binding.where(), var, width);
    return;
  }
  else if(expr.id() == ID_let)
  {
    // the values are outside the scope of the let's variables
    const auto &let_expr = to_let_expr(expr);
    for(const auto &value : let_expr.values())
      widest_index_width(value, var, width);
    if(!binds(let_expr.binding(), var))
      widest_index_width(let_expr.where(), var, width);
    return;
  }
  else if(expr.id() == ID_index)
  {
    if(auto index_width = widened_index_width(to_index_expr(expr), var))
      width = std::max(width, *index_width);
  }

  for(const auto &op : expr.operands())
    widest_index_width(op, var, width);
}

/// Replace the free occurrences of \p var in \p expr by expressions over
/// \p wide_var, as described for \ref widen_quantified_variables.
/// Unchanged subexpressions stay shared.
/// \param expr: expression to rewrite
/// \param var: the quantified variable
/// \param wide_var: the variable that replaces \p var, whose values are
///   the values of \p var
/// \return the rewritten expression, or an empty optional if \p expr has no
///   free occurrence of \p var
static std::optional<exprt> replace_variable(
  const exprt &expr,
  const symbol_exprt &var,
  const symbol_exprt &wide_var)
{
  if(can_cast_expr<binding_exprt>(expr))
  {
    const auto &binding = to_binding_expr(expr);
    if(binds(binding, var))
      return {};
    auto where = replace_variable(binding.where(), var, wide_var);
    if(!where.has_value())
      return {};
    exprt result = expr;
    to_binding_expr(result).where() = std::move(*where);
    return result;
  }
  else if(expr.id() == ID_let)
  {
    // the values are outside the scope of the let's variables
    const auto &let_expr = to_let_expr(expr);
    std::optional<let_exprt> result;
    for(std::size_t i = 0; i < let_expr.values().size(); ++i)
    {
      auto value = replace_variable(let_expr.values()[i], var, wide_var);
      if(value.has_value())
      {
        if(!result.has_value())
          result = let_expr;
        result->values()[i] = std::move(*value);
      }
    }
    if(!binds(let_expr.binding(), var))
    {
      auto where = replace_variable(let_expr.where(), var, wide_var);
      if(where.has_value())
      {
        if(!result.has_value())
          result = let_expr;
        result->where() = std::move(*where);
      }
    }
    if(!result.has_value())
      return {};
    return std::move(*result);
  }
  else if(expr.id() == ID_index)
  {
    const auto &index_expr = to_index_expr(expr);
    if(widened_index_width(index_expr, var).has_value())
    {
      index_exprt result = index_expr;
      auto array = replace_variable(index_expr.array(), var, wide_var);
      if(array.has_value())
        result.array() = std::move(*array);
      result.index() = typecast_exprt::conditional_cast(
        wide_var, to_array_type(index_expr.array().type()).index_type());
      return std::move(result);
    }
  }
  else if(
    expr.id() == ID_typecast && is_integer_bv(expr.type()) &&
    is_congruent_cast_chain(
      expr, var, to_bitvector_type(expr.type()).get_width()))
  {
    return typecast_exprt::conditional_cast(wide_var, expr.type());
  }
  else if(is_variable(expr, var))
    return typecast_exprt{wide_var, var.type()};

  std::optional<exprt> result;
  const auto &operands = expr.operands();
  for(std::size_t i = 0; i < operands.size(); ++i)
  {
    auto op = replace_variable(operands[i], var, wide_var);
    if(op.has_value())
    {
      if(!result.has_value())
        result = expr;
      result->operands()[i] = std::move(*op);
    }
  }
  return result;
}

/// \param identifier: the name of the variable to replace
/// \param [in,out] used: the names that occur in the quantifier; the
///   returned name is added
/// \return `identifier$wide`, or `identifier$wideN` with the smallest
///   positive integer N, whichever does not occur in \p used
static irep_idt
fresh_identifier(const irep_idt &identifier, std::unordered_set<irep_idt> &used)
{
  const std::string base = id2string(identifier) + "$wide";
  std::string candidate = base;
  for(std::size_t i = 1; !used.insert(irep_idt{candidate}).second; ++i)
    candidate = base + std::to_string(i);
  return irep_idt{candidate};
}

/// Rebind the variables of \p quantifier as described for
/// \ref widen_quantified_variables, assuming that quantifiers in its body
/// have already been rewritten.
/// \param quantifier: the quantifier to rewrite
/// \return the rewritten quantifier, or an empty optional if no variable is
///   rebound
static std::optional<exprt> widen_quantifier(const quantifier_exprt &quantifier)
{
  std::optional<quantifier_exprt> result;
  // the names of the symbols in the quantifier, computed once needed
  std::unordered_set<irep_idt> used;

  for(std::size_t i = 0; i < quantifier.variables().size(); ++i)
  {
    const symbol_exprt &var = quantifier.variables()[i];
    if(!is_integer_bv(var.type()))
      continue;
    const auto &var_type = to_integer_bitvector_type(var.type());
    const std::size_t width = var_type.get_width();

    std::size_t wide_width = width;
    widest_index_width(
      result.has_value() ? result->where() : quantifier.where(),
      var,
      wide_width);
    if(wide_width == width)
      continue;

    if(!result.has_value())
    {
      result = quantifier;
      quantifier.visit_pre(
        [&used](const exprt &e)
        {
          if(e.id() == ID_symbol)
            used.insert(to_symbol_expr(e).get_identifier());
        });
    }

    const typet wide_type = var_type.id() == ID_signedbv
                              ? typet{signedbv_typet{wide_width}}
                              : typet{unsignedbv_typet{wide_width}};
    const symbol_exprt wide_var{
      fresh_identifier(var.get_identifier(), used), wide_type};

    auto where = replace_variable(result->where(), var, wide_var);
    INVARIANT(
      where.has_value(),
      "a quantified variable that indexes an array is replaced");

    exprt in_range = binary_relation_exprt{
      wide_var, ID_le, from_integer(var_type.largest(), wide_type)};
    if(var_type.id() == ID_signedbv)
    {
      in_range = and_exprt{
        binary_relation_exprt{
          wide_var, ID_ge, from_integer(var_type.smallest(), wide_type)},
        std::move(in_range)};
    }

    if(result->id() == ID_forall)
      result->where() = implies_exprt{std::move(in_range), std::move(*where)};
    else
      result->where() = and_exprt{std::move(in_range), std::move(*where)};
    result->variables()[i] = wide_var;
  }

  if(!result.has_value())
    return {};
  return std::move(*result);
}

#ifdef SHARING
/// \return true iff more than one irep refers to the node of \p expr, so
///   that a walk over \p expr as a tree can meet the node more than once
static bool is_shared_node(const exprt &expr)
{
  return expr.read().ref_count > 1;
}
#else
static bool is_shared_node(const exprt &)
{
  return false;
}
#endif

/// Apply \ref widen_quantifier to each quantifier in \p expr, innermost
/// first.
/// \param expr: expression to rewrite
/// \param [in,out] cache: the results for the shared nodes of the
///   expression visited so far, so that each is visited once
/// \return the rewritten expression, or an empty optional if nothing changed
static std::optional<exprt> widen_quantified_variables_rec(
  const exprt &expr,
  std::unordered_map<const void *, std::optional<exprt>> &cache)
{
  const bool shared = is_shared_node(expr) && expr.has_operands();
  if(shared)
  {
    auto entry = cache.find(&expr.read());
    if(entry != cache.end())
      return entry->second;
  }

  std::optional<exprt> result;
  const auto &operands = expr.operands();
  for(std::size_t i = 0; i < operands.size(); ++i)
  {
    auto op = widen_quantified_variables_rec(operands[i], cache);
    if(op.has_value())
    {
      if(!result.has_value())
        result = expr;
      result->operands()[i] = std::move(*op);
    }
  }

  if(expr.id() == ID_forall || expr.id() == ID_exists)
  {
    auto widened =
      widen_quantifier(to_quantifier_expr(result.has_value() ? *result : expr));
    if(widened.has_value())
      result = std::move(widened);
  }

  if(shared)
    cache.emplace(&expr.read(), result);
  return result;
}

std::optional<exprt> widen_quantified_variables(const exprt &expr)
{
  std::unordered_map<const void *, std::optional<exprt>> cache;
  return widen_quantified_variables_rec(expr, cache);
}
