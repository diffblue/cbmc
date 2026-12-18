/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_util.h>
#include <util/invariant.h>
#include <util/magic.h>
#include <util/simplify_expr.h>
#include <util/ssa_expr.h>

#include "boolbv.h"

#include <algorithm>

/// A method to detect equivalence between experts that can contain typecast
static bool expr_eq(const exprt &expr1, const exprt &expr2)
{
  return skip_typecast(expr1) == skip_typecast(expr2);
}

/// To obtain the min value for the quantifier variable of the specified
/// forall/exists operator. The min variable is in the form of "!(var_expr >
/// constant)".
static std::optional<constant_exprt>
get_quantifier_var_min(const exprt &var_expr, const exprt &quantifier_expr)
{
  if(quantifier_expr.id()==ID_or)
  {
    /**
     * The min variable
     * is in the form of "!(var_expr >= constant)".
     */
    for(auto &x : quantifier_expr.operands())
    {
      if(x.id()!=ID_not)
        continue;
      exprt y = to_not_expr(x).op();
      if(y.id()!=ID_ge)
        continue;
      const auto &y_binary = to_binary_relation_expr(y);
      if(expr_eq(var_expr, y_binary.lhs()) && y_binary.rhs().is_constant())
      {
        return to_constant_expr(y_binary.rhs());
      }
    }

    if(var_expr.type().id() == ID_unsignedbv)
      return from_integer(0, var_expr.type());
  }
  else if(quantifier_expr.id() == ID_and)
  {
    // The minimum variable can be of the form `var_expr >= constant`, or
    // it can be of the form `var_expr == constant` (e.g. in the case where
    // the interval that bounds the variable is a singleton interval (set
    // with only one element)).
    for(auto &x : quantifier_expr.operands())
    {
      if(x.id() != ID_ge && x.id() != ID_equal)
        continue;
      const auto &x_binary = to_binary_relation_expr(x);
      if(expr_eq(var_expr, x_binary.lhs()) && x_binary.rhs().is_constant())
      {
        return to_constant_expr(x_binary.rhs());
      }
    }

    if(var_expr.type().id() == ID_unsignedbv)
      return from_integer(0, var_expr.type());
  }

  return {};
}

/// To obtain the max value for the quantifier variable of the specified
/// forall/exists operator.
static std::optional<constant_exprt>
get_quantifier_var_max(const exprt &var_expr, const exprt &quantifier_expr)
{
  if(quantifier_expr.id()==ID_or)
  {
    /**
     * The max variable
     * is in the form of "var_expr >= constant".
     */
    for(auto &x : quantifier_expr.operands())
    {
      if(x.id()!=ID_ge)
        continue;
      const auto &x_binary = to_binary_relation_expr(x);
      if(expr_eq(var_expr, x_binary.lhs()) && x_binary.rhs().is_constant())
      {
        const constant_exprt &over_expr = to_constant_expr(x_binary.rhs());

        mp_integer over_i = numeric_cast_v<mp_integer>(over_expr);

        /**
         * Due to the ''simplify'',
         * the ''over_i'' value we obtain here is not the exact
         * maximum index as specified in the original code.
         **/
        over_i-=1;
        return from_integer(over_i, x_binary.rhs().type());
      }
    }
  }
  else
  {
    // There are two potential forms we could come across here. The first one
    // is `!(var_expr >= constant)` - identified by the first if branch - and
    // the second is `var_expr == constant` - identified by the second else-if
    // branch. The second form could be met if previous simplification has
    // identified a singleton interval - see simplify_boolean_expr.cpp.
    for(auto &x : quantifier_expr.operands())
    {
      if(x.id() == ID_not)
      {
        exprt y = to_not_expr(x).op();
        if(y.id() != ID_ge)
          continue;
        const auto &y_binary = to_binary_relation_expr(y);
        if(expr_eq(var_expr, y_binary.lhs()) && y_binary.rhs().is_constant())
        {
          const constant_exprt &over_expr = to_constant_expr(y_binary.rhs());
          mp_integer over_i = numeric_cast_v<mp_integer>(over_expr);
          over_i -= 1;
          return from_integer(over_i, y_binary.rhs().type());
        }
      }
      else if(x.id() == ID_equal)
      {
        const auto &y_binary = to_binary_relation_expr(x);
        if(expr_eq(var_expr, y_binary.lhs()) && y_binary.rhs().is_constant())
        {
          return to_constant_expr(y_binary.rhs());
        }
      }
      else
      {
        // If you need special handling for a particular expression type (say,
        // after changes to the simplifier) you need to make sure that you add
        // an `else if` branch above, otherwise the expression will get skipped
        // and the constraints will not propagate correctly.
        continue;
      }
    }
  }

  return {};
}

static std::optional<exprt> eager_quantifier_instantiation(
  const quantifier_exprt &expr,
  const namespacet &ns)
{
  if(expr.variables().size() > 1)
  {
    // Qx,y.P(x,y) is the same as Qx.Qy.P(x,y)
    auto new_variables = expr.variables();
    new_variables.pop_back();
    auto new_expression = quantifier_exprt(
      expr.id(),
      expr.variables().back(),
      quantifier_exprt(expr.id(), new_variables, expr.where()));
    return eager_quantifier_instantiation(new_expression, ns);
  }

  const symbol_exprt &var_expr = expr.symbol();

  /**
   * We need to rewrite the forall/exists quantifier into
   * an OR/AND expr.
   **/

  const exprt where_simplified = simplify_expr(expr.where(), ns);

  if(
    (where_simplified == true || where_simplified == false) &&
    (var_expr.type().id() == ID_integer ||
     var_expr.type().id() == ID_rational || var_expr.type().id() == ID_real ||
     var_expr.type().id() == ID_bool ||
     (can_cast_type<bitvector_typet>(var_expr.type()) &&
      to_bitvector_type(var_expr.type()).get_width() > 0)))
  {
    return where_simplified;
  }

  if(var_expr.is_boolean())
  {
    // Expand in full.
    // This grows worst-case exponentially in the quantifier nesting depth.
    if(expr.id() == ID_forall)
    {
      // ∀b.f(b) <===> f(0)∧f(1)
      return and_exprt(
        expr.instantiate({false_exprt()}), expr.instantiate({true_exprt()}));
    }
    else if(expr.id() == ID_exists)
    {
      // ∃b.f(b) <===> f(0)∨f(1)
      return or_exprt(
        expr.instantiate({false_exprt()}), expr.instantiate({true_exprt()}));
    }
    else
      UNREACHABLE;
  }

  const std::optional<constant_exprt> min_i =
    get_quantifier_var_min(var_expr, where_simplified);
  const std::optional<constant_exprt> max_i =
    get_quantifier_var_max(var_expr, where_simplified);

  if(!min_i.has_value() || !max_i.has_value())
    return {};

  mp_integer lb = numeric_cast_v<mp_integer>(min_i.value());
  mp_integer ub = numeric_cast_v<mp_integer>(max_i.value());

  if(lb > ub)
    return {};

  auto expr_simplified =
    quantifier_exprt(expr.id(), expr.variables(), where_simplified);

  std::vector<exprt> expr_insts;
  for(mp_integer i = lb; i <= ub; ++i)
  {
    exprt constraint_expr =
      expr_simplified.instantiate({from_integer(i, var_expr.type())});
    expr_insts.push_back(constraint_expr);
  }

  if(expr.id() == ID_forall)
  {
    // maintain the domain constraint if it isn't guaranteed
    // by the instantiations (for a disjunction the domain
    // constraint is implied by the instantiations)
    if(where_simplified.id() == ID_and)
    {
      expr_insts.push_back(binary_predicate_exprt(
        var_expr, ID_gt, from_integer(lb, var_expr.type())));
      expr_insts.push_back(binary_predicate_exprt(
        var_expr, ID_le, from_integer(ub, var_expr.type())));
    }

    return simplify_expr(conjunction(expr_insts), ns);
  }
  else if(expr.id() == ID_exists)
  {
    // maintain the domain constraint if it isn't trivially satisfied
    // by the instantiations (for a conjunction the instantiations are
    // stronger constraints)
    if(where_simplified.id() == ID_or)
    {
      expr_insts.push_back(binary_predicate_exprt(
        var_expr, ID_gt, from_integer(lb, var_expr.type())));
      expr_insts.push_back(binary_predicate_exprt(
        var_expr, ID_le, from_integer(ub, var_expr.type())));
    }

    return simplify_expr(disjunction(expr_insts), ns);
  }

  UNREACHABLE;
}

literalt boolbvt::convert_quantifier(const quantifier_exprt &src)
{
  PRECONDITION(src.id() == ID_forall || src.id() == ID_exists);

  // We first worry about the scoping of the symbols bound by the quantifier.
  auto fresh_symbols = fresh_binding(src);

  // replace in where()
  auto where_replaced = src.instantiate(fresh_symbols);

  // produce new quantifier expression
  auto new_src =
    quantifier_exprt(src.id(), std::move(fresh_symbols), where_replaced);

  const auto res = eager_quantifier_instantiation(src, ns);

  if(res)
    return convert_bool(*res);

  // we failed to instantiate here, need to pass to post-processing
  quantifier_list.emplace_back(quantifiert(src, prop.new_variable()));

  return quantifier_list.back().l;
}

/// Whether \p expr is the symbol \p var, possibly under typecasts and zero
/// extensions (the SMT2 parser turns a widened index into a zero extension).
static bool is_var(const exprt &expr, const symbol_exprt &var)
{
  const exprt *e = &skip_typecast(expr);
  while(e->id() == ID_zero_extend)
    e = &skip_typecast(to_zero_extend_expr(*e).op());
  return *e == var;
}

/// Whether \p expr mentions the symbol \p var.
static bool mentions(const exprt &expr, const symbol_exprt &var)
{
  return has_subexpr(expr, [&var](const exprt &e) { return e == var; });
}

/// The part of the array index \p index that does not depend on \p var, if
/// \p index is `var + offset` (or `offset + var`, `var - offset`, or `var`,
/// with `var` possibly under a typecast) and `offset` does not mention `var`.
static std::optional<exprt>
index_offset(const exprt &index, const symbol_exprt &var)
{
  if(is_var(index, var))
    return from_integer(0, index.type());
  if(index.id() == ID_plus)
  {
    std::size_t var_operands = 0;
    exprt::operandst others;
    for(const auto &op : index.operands())
    {
      if(is_var(op, var))
        ++var_operands;
      else if(mentions(op, var))
        return {};
      else
        others.push_back(op);
    }
    if(var_operands != 1)
      return {};
    if(others.empty())
      return from_integer(0, index.type());
    if(others.size() == 1)
      return others.front();
    return plus_exprt{others, index.type()};
  }
  if(index.id() == ID_minus)
  {
    const auto &minus = to_minus_expr(index);
    if(is_var(minus.lhs(), var) && !mentions(minus.rhs(), var))
      return unary_minus_exprt{minus.rhs()};
  }
  return {};
}

/// Whether the arrays \p a and \p b are versions of the same array: equal up
/// to the SSA version (level 2) of the symbols they are built from.
static bool same_array(const exprt &a, const exprt &b)
{
  if(a.id() != b.id())
    return false;
  if(auto ssa_a = expr_try_dynamic_cast<ssa_exprt>(a))
  {
    auto ssa_b = expr_try_dynamic_cast<ssa_exprt>(b);
    return ssa_b && ssa_a->get_l1_object_identifier() ==
                      ssa_b->get_l1_object_identifier();
  }
  if(a.id() == ID_member)
    return to_member_expr(a).get_component_name() ==
             to_member_expr(b).get_component_name() &&
           same_array(
             to_member_expr(a).compound(), to_member_expr(b).compound());
  if(a.id() == ID_index)
    return to_index_expr(a).index() == to_index_expr(b).index() &&
           same_array(to_index_expr(a).array(), to_index_expr(b).array());
  // An array that field sensitivity split into its elements.
  if(a.id() == ID_array)
    return a.operands().size() == b.operands().size() && std::equal(
                                                           a.operands().begin(),
                                                           a.operands().end(),
                                                           b.operands().begin(),
                                                           same_array);
  return a == b;
}

/// The terms to instantiate the single variable \p var of a quantifier with
/// body \p where at: for each array read `a[var + offset]` in the body and each
/// read `a'[index]` of the same array in \p cache (the converted formula),
/// the value `index - offset`, which makes the two reads read the same element;
/// and, if `a` has a constant size of at most `MAX_FLATTENED_ARRAY_SIZE` and
/// the offset is constant, the values that read each of its elements.
static std::vector<exprt> instantiation_terms(
  const exprt &where,
  const symbol_exprt &var,
  const std::unordered_map<const exprt, bvt, irep_hash> &cache,
  const namespacet &ns)
{
  std::vector<std::pair<exprt, exprt>> reads; // (array, offset)
  where.visit_pre(
    [&](const exprt &e)
    {
      if(e.id() != ID_index)
        return;
      const auto &read = to_index_expr(e);
      if(!mentions(read.index(), var) || mentions(read.array(), var))
        return;
      if(auto offset = index_offset(read.index(), var))
        reads.emplace_back(read.array(), *offset);
    });
  std::vector<exprt> terms;
  if(reads.empty())
    return terms;
  // Every element of an array of a small constant size, read at a constant
  // offset, for formulas that use the array whole (an array equality reads no
  // element through an index). With an offset that is not constant, each such
  // instance would read through a multiplexer over the whole array.
  for(const auto &read : reads)
  {
    if(
      read.first.type().id() != ID_array ||
      !simplify_expr(read.second, ns).is_constant())
    {
      continue;
    }
    const auto size =
      numeric_cast<mp_integer>(to_array_type(read.first.type()).size());
    if(!size.has_value() || *size > MAX_FLATTENED_ARRAY_SIZE)
      continue;
    const typet &index_type = to_array_type(read.first.type()).index_type();
    for(mp_integer element = 0; element < *size; ++element)
    {
      exprt term = typecast_exprt::conditional_cast(
        minus_exprt{
          from_integer(element, index_type),
          typecast_exprt::conditional_cast(read.second, index_type)},
        var.type());
      terms.push_back(simplify_expr(std::move(term), ns));
    }
  }
  for(const auto &entry : cache)
  {
    // A read of an element of a multi-dimensional array, `a[e][f]`, also reads
    // the row `a[e]`, which is not in the cache when `a` is not flattened.
    for(const exprt *e = &entry.first; e->id() == ID_index;
        e = &to_index_expr(*e).array())
    {
      const auto &ground = to_index_expr(*e);
      for(const auto &read : reads)
      {
        if(!same_array(read.first, ground.array()))
          continue;
        // A zero extension of a value of the variable's type is that value,
        // so that the instance reads the element through the same index.
        const exprt &index =
          ground.index().id() == ID_zero_extend &&
              to_zero_extend_expr(ground.index()).op().type() == var.type() &&
              read.second.is_zero()
            ? to_zero_extend_expr(ground.index()).op()
            : ground.index();
        exprt term = typecast_exprt::conditional_cast(
          read.second.is_zero()
            ? index
            : minus_exprt{
                index,
                typecast_exprt::conditional_cast(read.second, index.type())},
          var.type());
        terms.push_back(simplify_expr(std::move(term), ns));
      }
    }
  }
  // Deterministic order (the cache is unordered), without duplicates.
  std::sort(terms.begin(), terms.end());
  terms.erase(std::unique(terms.begin(), terms.end()), terms.end());
  return terms;
}

/// Quantifiers whose range eager instantiation cannot expand (its bounds are
/// not constant, as when a loop counter bounds it) get two kinds of
/// constraints on their literal `l`. For `forall x. W(x)`:
/// 1. a Skolem witness for "false": `!l ==> !W(s)`, with `s` fresh;
/// 2. instances for "true": `l ==> W(t)`, for each term `t` of a finite set.
/// (`exists x. W(x)` is the dual: `l ==> W(s)`, and `!l ==> !W(t)`.)
/// Every model of the formula with the quantifier extends to a model of these
/// constraints (`l` set to the quantifier's value, `s` to a witness if there is
/// one), whatever set of terms is used and wherever the quantifier occurs: no
/// counterexample is lost. A model may set `l` to true where the quantifier is
/// false, if no instance is a witness: such a counterexample can be spurious.
/// The terms are the indices at which the formula reads the arrays that the
/// body reads at the variable (`instantiation_terms`), so that an assumed
/// quantifier over a prefix of an array, such as the invariant of a search
/// loop, constrains every element of the array that the formula reads,
/// including the witnesses of other quantifiers.
void boolbvt::finish_eager_conversion_quantifiers()
{
  // Converting the constraints may add nested quantifiers to the list.
  while(!quantifier_list.empty())
  {
    quantifier_listt quantifiers;
    std::swap(quantifiers, quantifier_list);

    // The witnesses first: their reads become instantiation terms.
    for(const auto &q : quantifiers)
    {
      const auto &quantifier = to_quantifier_expr(q.expr);
      if(quantifier.variables().size() > 1)
      {
        // Qx,y.P(x,y) is Qy.Qx.P(x,y), as in eager_quantifier_instantiation:
        // the outer quantifier gets instantiated, and its instances' inner
        // quantifiers are converted on the next round.
        auto inner_variables = quantifier.variables();
        inner_variables.pop_back();
        const quantifier_exprt nested{
          quantifier.id(),
          quantifier.variables().back(),
          quantifier_exprt{
            quantifier.id(), inner_variables, quantifier.where()}};
        prop.l_set_to_true(prop.lequal(q.l, convert(nested)));
        continue;
      }
      exprt::operandst skolems;
      for(const auto &s : fresh_binding(quantifier))
        skolems.push_back(s);
      const literalt witness = convert(quantifier.instantiate(skolems));
      if(quantifier.id() == ID_forall)
        prop.l_set_to_true(prop.lor(q.l, !witness));
      else
        prop.l_set_to_true(prop.limplies(q.l, witness));
    }

    // The terms of every quantifier, taken from the formula before any
    // instance is added: the instances read the arrays too, and their reads as
    // terms of the next quantifier would double the instances at each one.
    std::vector<std::vector<exprt>> terms;
    terms.reserve(quantifiers.size());
    for(const auto &q : quantifiers)
    {
      const auto &quantifier = to_quantifier_expr(q.expr);
      if(quantifier.variables().size() != 1)
        terms.emplace_back(); // converted through its nested form above
      else
        terms.push_back(instantiation_terms(
          quantifier.where(), quantifier.symbol(), bv_cache, ns));
    }

    auto quantifier_terms = terms.begin();
    for(const auto &q : quantifiers)
    {
      const auto &quantifier = to_quantifier_expr(q.expr);
      const std::vector<exprt> &instance_terms = *quantifier_terms++;
      if(quantifier.variables().size() != 1)
        continue;
      log.statistics() << "quantifier with a non-constant range: "
                       << instance_terms.size() << " instances"
                       << messaget::eom;
      for(const auto &term : instance_terms)
      {
        const literalt instance = convert(quantifier.instantiate({term}));
        if(quantifier.id() == ID_forall)
          prop.l_set_to_true(prop.limplies(q.l, instance));
        else
          prop.l_set_to_true(prop.lor(q.l, !instance));
      }
    }
  }
}
