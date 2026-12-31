/*******************************************************************\

Module: Variant of simplify_exprt that uses a value_sett

Author: Michael Tautschnig

\*******************************************************************/

#include "simplify_expr_with_value_set.h"

#include <util/expr_util.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/ssa_expr.h>

#include <pointer-analysis/add_failed_symbols.h>
#include <pointer-analysis/value_set.h>
#include <pointer-analysis/value_set_dereference.h>

#include "goto_symex_can_forward_propagate.h"

/// Compare one element of the value set of \p symbol_expr with
/// \p other_operand.
/// \param value_set_element: An element of the value set of \p symbol_expr
///   that is an object_descriptor_exprt
/// \param symbol_expr: The pointer symbol
/// \param other_operand: The expression the pointer is compared with
/// \param language_mode: The language mode
/// \param ns: A namespace
/// \return True or false if the simplifier decides whether the pointer that
///   \p value_set_element describes equals \p other_operand, and an empty
///   std::optional otherwise. An element that
///   value_set_dereferencet::should_ignore_value excludes compares false.
static std::optional<bool> compare_value_set_element(
  const exprt &value_set_element,
  const symbol_exprt &symbol_expr,
  const exprt &other_operand,
  const irep_idt language_mode,
  const namespacet &ns)
{
  if(value_set_dereferencet::should_ignore_value(
       value_set_element, false, language_mode))
  {
    return false;
  }

  value_set_dereferencet::valuet value =
    value_set_dereferencet::build_reference_to(
      value_set_element, symbol_expr, ns);

  // use the simplifier to test equality as we need to skip over typecasts
  // and cannot rely on canonical representations, which would permit a
  // simple syntactic equality test
  exprt test_equal = simplify_expr(
    equal_exprt{
      typecast_exprt::conditional_cast(value.pointer, other_operand.type()),
      other_operand},
    ns);
  if(test_equal == true)
    return true;
  else if(test_equal == false)
    return false;
  else
    return {};
}

/// Try to evaluate a simple pointer comparison.
/// \param operation: ID_equal or ID_not_equal
/// \param symbol_expr: The symbol expression in the condition
/// \param other_operand: The other expression in the condition; we only support
///   an address of expression, a typecast of an address of expression or a
///   null pointer, and return an empty std::optional in all other cases
/// \param value_set_elements: The value set of \p symbol_expr, as
///   simplify_expr_with_value_sett::get_value_set_elements returns it
/// \param language_mode: The language mode
/// \param ns: A namespace
/// \return If we were able to evaluate the condition as true or false then we
///   return that, otherwise we return an empty std::optional
static std::optional<exprt> try_evaluate_pointer_comparison(
  const irep_idt &operation,
  const symbol_exprt &symbol_expr,
  const exprt &other_operand,
  const simplify_expr_with_value_sett::value_set_elementst &value_set_elements,
  const irep_idt language_mode,
  const namespacet &ns)
{
  const constant_exprt *constant_expr =
    expr_try_dynamic_cast<constant_exprt>(other_operand);

  if(
    skip_typecast(other_operand).id() != ID_address_of &&
    (!constant_expr || !constant_expr->is_null_pointer()))
  {
    return {};
  }

  // We can't conclude anything about the value-set if it contains an unknown
  // or invalid element, a failed symbol or an element with unknown offset.
  if(value_set_elements.unknown)
    return {};

  const std::vector<exprt> &elements = value_set_elements.elements;

  if(elements.size() == 1)
  {
    const std::optional<bool> equal = compare_value_set_element(
      elements.front(), symbol_expr, other_operand, language_mode, ns);
    if(!equal.has_value())
      return {};
    // The symbol must have the value \p other_operand if that is the only
    // thing in the symbol's value-set, and it cannot have that value if the
    // only thing in its value-set is different.
    return *equal == (operation == ID_equal)
             ? static_cast<exprt>(true_exprt{})
             : static_cast<exprt>(false_exprt{});
  }

  // With more than one element in the value-set the comparison can only be
  // decided when no element may equal \p other_operand: the symbol then
  // cannot have that value. One element that may equal it is enough to give
  // up, so test first the elements that are most likely to: those with the
  // root object of \p other_operand. When the symbol is compared with the
  // address of each object in its value-set in turn, as in the case split of
  // a dereference, this makes each comparison cost one element test rather
  // than one test per element up to the matching one.
  std::vector<bool> tested(elements.size(), false);
  const exprt &other_object = skip_typecast(other_operand);
  if(other_object.id() == ID_address_of)
  {
    const auto candidates = value_set_elements.by_root_object.find(
      object_descriptor_exprt::root_object(
        to_address_of_expr(other_object).object()));
    if(candidates != value_set_elements.by_root_object.end())
    {
      for(const std::size_t index : candidates->second)
      {
        const std::optional<bool> equal = compare_value_set_element(
          elements[index], symbol_expr, other_operand, language_mode, ns);
        if(!equal.has_value() || *equal)
          return {};
        tested[index] = true;
      }
    }
  }

  for(std::size_t index = 0; index < elements.size(); ++index)
  {
    if(tested[index])
      continue;
    const std::optional<bool> equal = compare_value_set_element(
      elements[index], symbol_expr, other_operand, language_mode, ns);
    if(!equal.has_value() || *equal)
      return {};
  }

  // The symbol cannot possibly have the value \p other_operand because no
  // element of the symbol's value-set equals it
  return operation == ID_equal ? static_cast<exprt>(false_exprt{})
                               : static_cast<exprt>(true_exprt{});
}

const simplify_expr_with_value_sett::value_set_elementst &
simplify_expr_with_value_sett::get_value_set_elements(
  const ssa_exprt &ssa_symbol_expr)
{
  ssa_exprt l1_expr{ssa_symbol_expr};
  l1_expr.remove_level_2();

  auto entry =
    value_set_cache.emplace(l1_expr.get_identifier(), value_set_elementst{});
  value_set_elementst &result = entry.first->second;
  if(!entry.second)
    return result;

  result.elements = value_set.get_value_set(l1_expr, ns);

  for(std::size_t index = 0; index < result.elements.size(); ++index)
  {
    const exprt &value_set_element = result.elements[index];
    if(
      value_set_element.id() == ID_unknown ||
      value_set_element.id() == ID_invalid ||
      is_failed_symbol(
        to_object_descriptor_expr(value_set_element).root_object()) ||
      to_object_descriptor_expr(value_set_element).offset().id() == ID_unknown)
    {
      result.unknown = true;
      result.by_root_object.clear();
      break;
    }

    result
      .by_root_object[to_object_descriptor_expr(value_set_element)
                        .root_object()]
      .push_back(index);
  }

  return result;
}

simplify_exprt::resultt<> simplify_expr_with_value_sett::simplify_inequality(
  const binary_relation_exprt &expr)
{
  if(expr.id() != ID_equal && expr.id() != ID_notequal)
    return simplify_exprt::simplify_inequality(expr);

  if(!can_cast_type<pointer_typet>(to_binary_expr(expr).op0().type()))
    return simplify_exprt::simplify_inequality(expr);

  exprt lhs = to_binary_expr(expr).op0(), rhs = to_binary_expr(expr).op1();
  if(can_cast_expr<symbol_exprt>(rhs))
    std::swap(lhs, rhs);

  const symbol_exprt *symbol_expr_lhs =
    expr_try_dynamic_cast<symbol_exprt>(lhs);

  if(!symbol_expr_lhs)
    return simplify_exprt::simplify_inequality(expr);

  if(!goto_symex_can_forward_propagatet(ns)(rhs))
    return simplify_exprt::simplify_inequality(expr);

  auto maybe_constant = try_evaluate_pointer_comparison(
    expr.id(),
    *symbol_expr_lhs,
    rhs,
    get_value_set_elements(to_ssa_expr(*symbol_expr_lhs)),
    language_mode,
    ns);
  if(maybe_constant.has_value())
    return changed(*maybe_constant);
  else
    return unchanged(expr);
}

simplify_exprt::resultt<>
simplify_expr_with_value_sett::simplify_inequality_pointer_object(
  const binary_relation_exprt &expr)
{
  PRECONDITION(expr.id() == ID_equal || expr.id() == ID_notequal);
  PRECONDITION(expr.is_boolean());

  auto collect_objects = [this](const exprt &pointer)
  {
    std::set<exprt> objects;
    if(auto address_of = expr_try_dynamic_cast<address_of_exprt>(pointer))
    {
      objects.insert(
        object_descriptor_exprt::root_object(address_of->object()));
    }
    else if(auto ssa_expr = expr_try_dynamic_cast<ssa_exprt>(pointer))
    {
      ssa_exprt l1_expr{*ssa_expr};
      l1_expr.remove_level_2();
      const std::vector<exprt> value_set_elements =
        value_set.get_value_set(l1_expr, ns);

      for(const auto &value_set_element : value_set_elements)
      {
        if(
          value_set_element.id() == ID_unknown ||
          value_set_element.id() == ID_invalid ||
          is_failed_symbol(
            to_object_descriptor_expr(value_set_element).root_object()))
        {
          objects.clear();
          break;
        }

        objects.insert(
          to_object_descriptor_expr(value_set_element).root_object());
      }
    }
    return objects;
  };

  auto lhs_objects =
    collect_objects(to_pointer_object_expr(expr.lhs()).pointer());
  auto rhs_objects =
    collect_objects(to_pointer_object_expr(expr.rhs()).pointer());

  if(lhs_objects.size() == 1 && lhs_objects == rhs_objects)
  {
    // there is exactly one pointed-to object on both left-hand and right-hand
    // side, and that object is the same
    return expr.id() == ID_equal ? changed(static_cast<exprt>(true_exprt{}))
                                 : changed(static_cast<exprt>(false_exprt{}));
  }

  std::list<exprt> intersection;
  std::set_intersection(
    lhs_objects.begin(),
    lhs_objects.end(),
    rhs_objects.begin(),
    rhs_objects.end(),
    std::back_inserter(intersection));
  if(!lhs_objects.empty() && !rhs_objects.empty() && intersection.empty())
  {
    // all pointed-to objects on the left-hand side are different from any of
    // the pointed-to objects on the right-hand side
    return expr.id() == ID_equal ? changed(static_cast<exprt>(false_exprt{}))
                                 : changed(static_cast<exprt>(true_exprt{}));
  }

  return simplify_exprt::simplify_inequality_pointer_object(expr);
}

simplify_exprt::resultt<>
simplify_expr_with_value_sett::simplify_pointer_offset(
  const pointer_offset_exprt &expr)
{
  const exprt &ptr = expr.pointer();

  if(ptr.type().id() != ID_pointer)
    return unchanged(expr);

  const ssa_exprt *ssa_symbol_expr = expr_try_dynamic_cast<ssa_exprt>(ptr);

  if(!ssa_symbol_expr)
    return simplify_exprt::simplify_pointer_offset(expr);

  ssa_exprt l1_expr{*ssa_symbol_expr};
  l1_expr.remove_level_2();
  const std::vector<exprt> value_set_elements =
    value_set.get_value_set(l1_expr, ns);

  std::optional<exprt> offset;

  for(const auto &value_set_element : value_set_elements)
  {
    if(
      value_set_element.id() == ID_unknown ||
      value_set_element.id() == ID_invalid ||
      is_failed_symbol(
        to_object_descriptor_expr(value_set_element).root_object()) ||
      to_object_descriptor_expr(value_set_element).offset().id() == ID_unknown)
    {
      offset.reset();
      break;
    }

    exprt this_offset = to_object_descriptor_expr(value_set_element).offset();
    if(
      this_offset.id() == ID_unknown ||
      (offset.has_value() && this_offset != *offset))
    {
      offset.reset();
      break;
    }
    else if(!offset.has_value())
    {
      offset = this_offset;
    }
  }

  if(!offset.has_value())
    return simplify_exprt::simplify_pointer_offset(expr);

  return changed(
    simplify_rec(typecast_exprt::conditional_cast(*offset, expr.type())));
}
