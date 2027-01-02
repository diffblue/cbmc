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
#include <util/std_expr.h>

#include <solvers/prop/literal_expr.h>

#include "boolbv.h"
#include "literal_vector_expr.h"

#include <algorithm>
#include <unordered_set>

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

/// The identifiers of the variables that binders inside \p expr bind
/// (quantifiers, lambdas, array comprehensions and lets).
static std::unordered_set<irep_idt> bound_identifiers(const exprt &expr)
{
  std::unordered_set<irep_idt> result;
  expr.visit_pre(
    [&result](const exprt &e)
    {
      if(const auto binding = expr_try_dynamic_cast<binding_exprt>(e))
      {
        for(const auto &variable : binding->variables())
          result.insert(variable.get_identifier());
      }
      else if(const auto let = expr_try_dynamic_cast<let_exprt>(e))
      {
        for(const auto &variable : let->variables())
          result.insert(variable.get_identifier());
      }
    });
  return result;
}

/// Whether \p expr mentions a symbol whose identifier is in \p identifiers.
static bool
mentions_any(const exprt &expr, const std::unordered_set<irep_idt> &identifiers)
{
  return has_subexpr(
    expr,
    [&identifiers](const exprt &e)
    {
      return e.id() == ID_symbol &&
             identifiers.count(to_symbol_expr(e).get_identifier()) != 0;
    });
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
/// read `a'[index]` of the same array in \p ground_reads (the array reads of
/// the converted formula), the value `index - offset`, which makes the two
/// reads read the same element; and, if `a` has a constant size of at most
/// `MAX_FLATTENED_ARRAY_SIZE` and the offset is constant, the values that read
/// each of its elements.
/// No term mentions a variable that a binder inside \p where binds: the
/// instantiation would capture it, and the instance would not be implied by
/// the quantifier (for `forall x. exists y. a[x + y] == 1`, the term `e - y`
/// for a read `a[e]` would give `exists y. a[e] == 1`).
static std::vector<exprt> instantiation_terms(
  const exprt &where,
  const symbol_exprt &var,
  const std::vector<exprt> &ground_reads,
  const namespacet &ns)
{
  std::unordered_set<irep_idt> bound = bound_identifiers(where);
  bound.insert(var.get_identifier());
  std::vector<std::pair<exprt, exprt>> reads; // (array, offset)
  where.visit_pre(
    [&](const exprt &e)
    {
      if(e.id() != ID_index)
        return;
      const auto &read = to_index_expr(e);
      if(!mentions(read.index(), var) || mentions(read.array(), var))
        return;
      auto offset = index_offset(read.index(), var);
      if(offset.has_value() && !mentions_any(*offset, bound))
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
  for(const auto &ground_read : ground_reads)
  {
    // A read of an element of a multi-dimensional array, `a[e][f]`, also reads
    // the row `a[e]`, which is not in the cache when `a` is not flattened.
    for(const exprt *e = &ground_read; e->id() == ID_index;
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
  // The reads of the converted formula do not mention bound variables, but an
  // instance with one would not follow from the quantifier, so make sure.
  terms.erase(
    std::remove_if(
      terms.begin(),
      terms.end(),
      [&bound](const exprt &term) { return mentions_any(term, bound); }),
    terms.end());
  // Deterministic order (the caches are unordered), without duplicates.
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
        // Qx,y.P(x,y) is Qx.Qy.P(x,y): the outer quantifier gets instantiated,
        // and its instances' inner quantifiers are converted on the next
        // round. The last variable is innermost, so that it binds a name that
        // occurs twice, as in binding_exprt::instantiate.
        const auto &variables = quantifier.variables();
        const quantifier_exprt nested{
          quantifier.id(),
          variables.front(),
          quantifier_exprt{
            quantifier.id(),
            binding_exprt::variablest(
              std::next(variables.begin()), variables.end()),
            quantifier.where()}};
        prop.l_set_to_true(prop.lequal(q.l, convert(nested)));
        continue;
      }
      // The Skolem constant is made of fresh literals rather than a symbol:
      // a symbol of the formula, even one declared after this conversion,
      // could have the name of a fresh symbol.
      const typet &type = quantifier.symbol().type();
      const exprt skolem = type.id() == ID_bool
                             ? exprt{literal_exprt{prop.new_variable()}}
                             : exprt{literal_vector_exprt{
                                 prop.new_variables(boolbv_width(type)), type}};
      const literalt witness = convert(quantifier.instantiate({skolem}));
      if(quantifier.id() == ID_forall)
        prop.l_set_to_true(prop.lor(q.l, !witness));
      else
        prop.l_set_to_true(prop.limplies(q.l, witness));
    }

    // The terms of every quantifier, taken from the formula before any
    // instance is added: the instances read the arrays too, and their reads as
    // terms of the next quantifier would double the instances at each one.
    // Reads of Boolean elements are converted to literals, which are cached
    // apart from the bit-vectors.
    std::vector<exprt> ground_reads;
    for(const auto &entry : bv_cache)
    {
      if(entry.first.id() == ID_index)
        ground_reads.push_back(entry.first);
    }
    for(const auto &entry : get_cache())
    {
      if(entry.first.id() == ID_index)
        ground_reads.push_back(entry.first);
    }
    std::vector<std::vector<exprt>> terms;
    terms.reserve(quantifiers.size());
    for(const auto &q : quantifiers)
    {
      const auto &quantifier = to_quantifier_expr(q.expr);
      if(quantifier.variables().size() != 1)
        terms.emplace_back(); // converted through its nested form above
      else
        terms.push_back(instantiation_terms(
          quantifier.where(), quantifier.symbol(), ground_reads, ns));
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
