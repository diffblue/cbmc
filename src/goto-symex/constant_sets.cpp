/*******************************************************************\

Module: Symbolic Execution

Author: Kiro

\*******************************************************************/

/// \file
/// Sets of constants that L2 SSA names may be

#include "constant_sets.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/namespace.h>
#include <util/replace_expr.h>
#include <util/simplify_expr.h>
#include <util/ssa_expr.h>
#include <util/std_types.h>

#include "goto_symex_can_forward_propagate.h"

#include <algorithm>
#include <unordered_set>
#include <utility>

/// Whether values of \p type may contain pointers.
static bool has_pointer(const typet &type, const namespacet &ns)
{
  if(type.id() == ID_pointer)
    return true;
  if(type.id() == ID_struct_tag)
    return has_pointer(ns.follow_tag(to_struct_tag_type(type)), ns);
  if(type.id() == ID_union_tag)
    return has_pointer(ns.follow_tag(to_union_tag_type(type)), ns);
  if(type.id() == ID_struct || type.id() == ID_union)
  {
    for(const auto &component : to_struct_union_type(type).components())
    {
      if(has_pointer(component.type(), ns))
        return true;
    }
    return false;
  }
  if(type.id() == ID_array)
    return has_pointer(to_array_type(type).element_type(), ns);
  return false;
}

static bool is_integer_type(const typet &type)
{
  return type.id() == ID_signedbv || type.id() == ID_unsignedbv;
}

void constant_setst::sett::insert(const exprt &constant)
{
  if(!constant.is_constant() || !is_integer_type(constant.type()))
  {
    integers = false;
    if(!constants.has_key(constant))
      constants.insert(constant, true);
    return;
  }
  // (in the form that from_integer gives, which membership tests use)
  const mp_integer value =
    numeric_cast_v<mp_integer>(to_constant_expr(constant));
  const exprt key = from_integer(value, constant.type());
  if(constants.has_key(key))
    return;
  constants.insert(key, true);
  if(constants.size() == 1)
    least = greatest = value;
  else
  {
    least = std::min(least, value);
    greatest = std::max(greatest, value);
  }
}

const constant_setst::sett *
constant_setst::find(const irep_idt &l2_identifier) const
{
  const auto entry = sets.find(l2_identifier);
  if(!entry.has_value())
    return nullptr;
  return entry->get().get();
}

std::optional<std::vector<exprt>>
constant_setst::constants(const irep_idt &l2_identifier) const
{
  const sett *set = find(l2_identifier);
  if(set == nullptr)
    return {};
  std::vector<exprt> result;
  set->constants.iterate([&result](const exprt &constant, const bool &)
                         { result.push_back(constant); });
  return result;
}

void constant_setst::record(
  const ssa_exprt &l2_lhs,
  const exprt &rhs,
  const namespacet &ns)
{
  // (a Boolean value is always one of its two constants)
  if(
    (rhs.id() != ID_if && rhs.id() != ID_symbol) ||
    rhs.type().id() == ID_bool || rhs.type().id() == ID_c_bool ||
    has_pointer(rhs.type(), ns))
  {
    return;
  }
  const irep_idt &identifier = l2_lhs.get_identifier();
  INVARIANT(!sets.has_key(identifier), "an L2 name is assigned at most once");

  // a copy shares the set
  if(rhs.id() == ID_symbol)
  {
    const auto entry = sets.find(to_symbol_expr(rhs).get_identifier());
    if(entry.has_value())
      sets.insert(identifier, entry->get());
    return;
  }

  // the cases of nested conditional expressions: constants and sets
  const goto_symex_can_forward_propagatet is_constant{ns};
  std::vector<exprt> constants;
  std::vector<std::shared_ptr<const sett>> parts;
  std::vector<const exprt *> todo{&rhs};
  while(!todo.empty())
  {
    const exprt &e = *todo.back();
    todo.pop_back();
    if(e.id() == ID_if)
    {
      todo.push_back(&to_if_expr(e).false_case());
      todo.push_back(&to_if_expr(e).true_case());
    }
    else if(e.id() == ID_symbol)
    {
      const auto entry = sets.find(to_symbol_expr(e).get_identifier());
      if(!entry.has_value())
        return;
      parts.push_back(entry->get());
    }
    else if(is_constant(e))
      constants.push_back(e);
    else
      return;
  }

  // the union, which shares the largest part's representation
  const auto base = std::max_element(
    parts.begin(),
    parts.end(),
    [](
      const std::shared_ptr<const sett> &a,
      const std::shared_ptr<const sett> &b)
    { return a->constants.size() < b->constants.size(); });
  auto result = base == parts.end() ? std::make_shared<sett>()
                                    : std::make_shared<sett>(**base);
  for(const auto &part : parts)
  {
    if(part != *base)
    {
      part->constants.iterate([&result](const exprt &constant, const bool &)
                              { result->insert(constant); });
    }
  }
  for(const auto &constant : constants)
    result->insert(constant);
  if(result->constants.size() >= 2)
    sets.insert(identifier, std::move(result));
}

/// The first symbol of \p expr (depth first), or nullptr.
static const symbol_exprt *first_symbol(const exprt &expr)
{
  std::vector<const exprt *> todo{&expr};
  while(!todo.empty())
  {
    const exprt &e = *todo.back();
    todo.pop_back();
    if(e.id() == ID_symbol)
      return &to_symbol_expr(e);
    for(auto op = e.operands().rbegin(); op != e.operands().rend(); ++op)
      todo.push_back(&*op);
  }
  return nullptr;
}

/// Whether \p expr has no symbol other than \p symbol.
static bool is_only_symbol(const exprt &expr, const symbol_exprt &symbol)
{
  // (operands that the expression shares are visited once)
  std::unordered_set<const exprt *> visited;
  std::vector<const exprt *> todo{&expr};
  while(!todo.empty())
  {
    const exprt &e = *todo.back();
    todo.pop_back();
    if(e.id() == ID_symbol)
    {
      if(to_symbol_expr(e).get_identifier() != symbol.get_identifier())
        return false;
      continue;
    }
    if(e.operands().empty() || !visited.insert(&e).second)
      continue;
    for(const auto &op : e.operands())
      todo.push_back(&op);
  }
  return true;
}

namespace
{
/// A Boolean combination of comparisons of an integer symbol with constants,
/// evaluated for values of the symbol without the simplifier.
class comparisonst
{
public:
  comparisonst(const exprt &formula, const symbol_exprt &symbol)
    : formula(formula), symbol(symbol)
  {
  }

  /// Whether the formula has that form; collects the constants
  bool parse()
  {
    return parse(formula);
  }

  bool holds(const mp_integer &value) const
  {
    return holds(formula, value);
  }

  /// the constants that the symbol is compared with
  std::vector<mp_integer> points;

private:
  const exprt &formula;
  const symbol_exprt &symbol;

  /// The constant that \p relation compares the symbol with, and whether the
  /// symbol is the left operand.
  std::optional<std::pair<mp_integer, bool>>
  comparison(const exprt &relation) const
  {
    const auto &binary = to_binary_expr(relation);
    const bool left = binary.op0() == symbol;
    const exprt &other = left ? binary.op1() : binary.op0();
    if((!left && binary.op1() != symbol) || !other.is_constant())
      return {};
    const auto value = numeric_cast<mp_integer>(to_constant_expr(other));
    if(!value.has_value())
      return {};
    return std::pair<mp_integer, bool>{*value, left};
  }

  static bool is_relation(const irep_idt &id)
  {
    return id == ID_equal || id == ID_notequal || id == ID_lt || id == ID_le ||
           id == ID_gt || id == ID_ge;
  }

  bool parse(const exprt &e)
  {
    if(e.is_true() || e.is_false())
      return true;
    if(e.id() == ID_and || e.id() == ID_or || e.id() == ID_not)
    {
      for(const auto &op : e.operands())
      {
        if(!op.is_boolean() || !parse(op))
          return false;
      }
      return true;
    }
    if(is_relation(e.id()) && e.operands().size() == 2)
    {
      const auto c = comparison(e);
      if(!c.has_value())
        return false;
      points.push_back(c->first);
      return true;
    }
    return false;
  }

  bool holds(const exprt &e, const mp_integer &value) const
  {
    if(e.is_true())
      return true;
    if(e.is_false())
      return false;
    if(e.id() == ID_and)
    {
      return std::all_of(
        e.operands().begin(),
        e.operands().end(),
        [this, &value](const exprt &op) { return holds(op, value); });
    }
    if(e.id() == ID_or)
    {
      return std::any_of(
        e.operands().begin(),
        e.operands().end(),
        [this, &value](const exprt &op) { return holds(op, value); });
    }
    if(e.id() == ID_not)
      return !holds(to_not_expr(e).op(), value);
    const auto c = comparison(e);
    CHECK_RETURN(c.has_value());
    // value REL constant, or constant REL value
    const mp_integer &a = c->second ? value : c->first;
    const mp_integer &b = c->second ? c->first : value;
    if(e.id() == ID_equal)
      return a == b;
    if(e.id() == ID_notequal)
      return a != b;
    if(e.id() == ID_lt)
      return a < b;
    if(e.id() == ID_le)
      return a <= b;
    if(e.id() == ID_gt)
      return a > b;
    PRECONDITION(e.id() == ID_ge);
    return a >= b;
  }
};

/// The constants of a set grouped by the value of a formula of comparisons:
/// each constant that the formula mentions and the set has, and each range
/// between them that the set's least to greatest constant overlaps
struct classt
{
  bool holds;
  /// the class's one constant, if it is known to have exactly one
  std::optional<mp_integer> value;
  /// whether the class is known to have a constant of the set
  bool certain;
};

std::vector<classt> classes(
  const comparisonst &formula,
  const constant_setst::sett &set,
  const typet &type)
{
  std::vector<mp_integer> points = formula.points;
  std::sort(points.begin(), points.end());
  points.erase(std::unique(points.begin(), points.end()), points.end());
  std::vector<classt> result;
  for(const auto &point : points)
  {
    if(set.constants.has_key(from_integer(point, type)))
      result.push_back({formula.holds(point), point, true});
  }
  // the ranges below, between and above the points
  for(std::size_t i = 0; i <= points.size(); ++i)
  {
    const mp_integer low =
      i == 0 ? set.least : std::max(points[i - 1] + 1, set.least);
    const mp_integer high =
      i == points.size() ? set.greatest : std::min(points[i] - 1, set.greatest);
    if(low > high)
      continue;
    // (the least and the greatest constant are constants of the set)
    const bool certain = low == set.least || high == set.greatest;
    std::optional<mp_integer> value;
    if(certain && low == high)
      value = low;
    result.push_back({formula.holds(low), value, certain});
  }
  return result;
}

/// \p expr with \p constant for \p symbol, simplified
exprt instance(
  const exprt &expr,
  const symbol_exprt &symbol,
  const exprt &constant,
  const namespacet &ns)
{
  exprt result = expr;
  replace_expr(symbol, constant, result);
  return simplify_expr(std::move(result), ns);
}
} // namespace

std::optional<exprt>
constant_setst::evaluate(const exprt &expr, const namespacet &ns) const
{
  if(sets.empty())
    return {};
  // (most symbols have no set: look for it before checking that there is no
  // other symbol)
  const symbol_exprt *symbol = first_symbol(expr);
  if(symbol == nullptr)
    return {};
  const sett *set = find(symbol->get_identifier());
  if(set == nullptr || !is_only_symbol(expr, *symbol))
    return {};

  if(set->integers && is_integer_type(symbol->type()) && expr.is_boolean())
  {
    comparisonst formula{expr, *symbol};
    if(formula.parse())
    {
      bool all_hold = true, none_holds = true;
      bool certain_hold = false, certain_fail = false;
      for(const auto &c : classes(formula, *set, symbol->type()))
      {
        (c.holds ? none_holds : all_hold) = false;
        (c.holds ? certain_hold : certain_fail) |= c.certain;
      }
      if(all_hold)
        return true_exprt{};
      if(none_holds)
        return false_exprt{};
      if(certain_hold && certain_fail)
        return {};
      // (it depends on whether the set has a constant in a range)
    }
  }

  // each constant
  std::optional<exprt> result;
  for(const auto &entry : set->constants.get_view())
  {
    exprt value = instance(expr, *symbol, entry.first, ns);
    if(!value.is_constant() || (result.has_value() && *result != value))
      return {};
    result = std::move(value);
  }
  return result;
}

std::optional<std::pair<symbol_exprt, exprt>>
constant_setst::only_value(const exprt &condition, const namespacet &ns) const
{
  if(sets.empty())
    return {};
  const symbol_exprt *symbol = first_symbol(condition);
  if(symbol == nullptr)
    return {};
  const sett *set = find(symbol->get_identifier());
  if(set == nullptr || !is_only_symbol(condition, *symbol))
    return {};

  if(set->integers && is_integer_type(symbol->type()))
  {
    comparisonst formula{condition, *symbol};
    if(formula.parse())
    {
      std::vector<classt> holding;
      for(const auto &c : classes(formula, *set, symbol->type()))
      {
        if(c.holds)
          holding.push_back(c);
      }
      const auto certain = std::count_if(
        holding.begin(),
        holding.end(),
        [](const classt &c) { return c.certain; });
      if(holding.empty() || certain >= 2)
        return {};
      if(holding.size() == 1 && holding.front().value.has_value())
      {
        return std::pair<symbol_exprt, exprt>{
          *symbol, from_integer(*holding.front().value, symbol->type())};
      }
      // (it depends on which constants the set has in a range)
    }
  }

  // each constant
  std::optional<exprt> found;
  for(const auto &entry : set->constants.get_view())
  {
    if(instance(condition, *symbol, entry.first, ns).is_false())
      continue;
    if(found.has_value())
      return {};
    found = entry.first;
  }
  if(!found.has_value())
    return {};
  return std::pair<symbol_exprt, exprt>{*symbol, *found};
}
