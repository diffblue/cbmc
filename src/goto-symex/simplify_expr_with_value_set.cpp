/*******************************************************************\

Module: Variant of simplify_exprt that uses a value_sett

Author: Michael Tautschnig

\*******************************************************************/

#include "simplify_expr_with_value_set.h"

#include <util/expr_util.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/simplify_expr.h>
#include <util/ssa_expr.h>

#include <pointer-analysis/add_failed_symbols.h>
#include <pointer-analysis/value_set.h>
#include <pointer-analysis/value_set_dereference.h>

#include "goto_symex_can_forward_propagate.h"

#include <algorithm>

/// \p expr without typecasts from one pointer type to another: these do not
/// change the object pointed to.
static const exprt &skip_pointer_typecast(const exprt &expr)
{
  const exprt *result = &expr;
  while(result->id() == ID_typecast &&
        to_typecast_expr(*result).op().type().id() == ID_pointer)
  {
    result = &to_typecast_expr(*result).op();
  }
  return *result;
}

/// Whether the value-set element \p value_set_element names a known object,
/// that is, not an unknown or invalid object, not a failed symbol, and not
/// an integer address: the back ends take the object of a pointer converted
/// from an integer from the bits of the integer, which may be any object,
/// including the invalid one.
static bool is_known_object(const exprt &value_set_element)
{
  if(
    value_set_element.id() == ID_unknown ||
    value_set_element.id() == ID_invalid)
  {
    return false;
  }
  const exprt &root_object =
    to_object_descriptor_expr(value_set_element).root_object();
  return !is_failed_symbol(root_object) &&
         root_object.id() != ID_integer_address;
}

/// Try to evaluate a simple pointer comparison.
/// \param operation: ID_equal or ID_not_equal
/// \param symbol_expr: The symbol expression in the condition
/// \param other_operand: The other expression in the condition; we only support
///   an address of expression, a typecast of an address of expression or a
///   null pointer, and return an empty std::optional in all other cases
/// \param value_set: The value-set for looking up what the symbol can point to
/// \param language_mode: The language mode
/// \param ns: A namespace
/// \return If we were able to evaluate the condition as true or false then we
///   return that, otherwise we return an empty std::optional
static std::optional<exprt> try_evaluate_pointer_comparison(
  const irep_idt &operation,
  const symbol_exprt &symbol_expr,
  const exprt &other_operand,
  const value_sett &value_set,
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

  const ssa_exprt *ssa_symbol_expr =
    expr_try_dynamic_cast<ssa_exprt>(symbol_expr);

  ssa_exprt l1_expr{*ssa_symbol_expr};
  l1_expr.remove_level_2();
  const std::vector<exprt> value_set_elements =
    value_set.get_value_set(l1_expr, ns);

  bool constant_found = false;

  for(const auto &value_set_element : value_set_elements)
  {
    if(
      value_set_element.id() == ID_unknown ||
      value_set_element.id() == ID_invalid ||
      is_failed_symbol(
        to_object_descriptor_expr(value_set_element).root_object()) ||
      to_object_descriptor_expr(value_set_element).offset().id() == ID_unknown)
    {
      // We can't conclude anything about the value-set
      return {};
    }

    if(!constant_found)
    {
      if(value_set_dereferencet::should_ignore_value(
           value_set_element, false, language_mode))
      {
        continue;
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
      {
        constant_found = true;
        // We can't break because we have to make sure we find any instances of
        // ID_unknown or ID_invalid
      }
      else if(test_equal != false)
      {
        // We can't conclude anything about the value-set
        return {};
      }
    }
  }

  if(!constant_found)
  {
    // The symbol cannot possibly have the value \p other_operand because it
    // isn't in the symbol's value-set
    return operation == ID_equal ? static_cast<exprt>(false_exprt{})
                                 : static_cast<exprt>(true_exprt{});
  }
  else if(value_set_elements.size() == 1)
  {
    // The symbol must have the value \p other_operand because it is the only
    // thing in the symbol's value-set
    return operation == ID_equal ? static_cast<exprt>(true_exprt{})
                                 : static_cast<exprt>(false_exprt{});
  }
  else
  {
    return {};
  }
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
    expr.id(), *symbol_expr_lhs, rhs, value_set, language_mode, ns);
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

  auto collect_objects = [this](const exprt &pointer_expr)
  {
    const exprt &pointer = skip_pointer_typecast(pointer_expr);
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
        if(!is_known_object(value_set_element))
        {
          objects.clear();
          break;
        }

        const exprt &root_object =
          to_object_descriptor_expr(value_set_element).root_object();
        // value sets give the null object the type that the pointer points
        // to, but all null pointers point to the same object
        if(root_object.id() == ID_null_object)
          objects.insert(exprt{ID_null_object, empty_typet{}});
        else
          objects.insert(root_object);
      }
    }
    else if(
      pointer.is_constant() && to_constant_expr(pointer).is_null_pointer())
    {
      objects.insert(exprt{ID_null_object, empty_typet{}});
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

/// The value-set elements of the pointer \p pointer, seen through typecasts
/// between pointer types, or an empty optional if \p pointer is no SSA symbol
/// of pointer type.
static std::optional<std::vector<exprt>> pointer_value_set_elements(
  const exprt &pointer,
  const value_sett &value_set,
  const namespacet &ns)
{
  const exprt &ptr = skip_pointer_typecast(pointer);
  const ssa_exprt *ssa_symbol_expr = expr_try_dynamic_cast<ssa_exprt>(ptr);

  if(!ssa_symbol_expr || ptr.type().id() != ID_pointer)
    return {};

  ssa_exprt l1_expr{*ssa_symbol_expr};
  l1_expr.remove_level_2();
  return value_set.get_value_set(l1_expr, ns);
}

simplify_exprt::resultt<> simplify_expr_with_value_sett::simplify_object_size(
  const object_size_exprt &expr)
{
  const auto value_set_elements =
    pointer_value_set_elements(expr.pointer(), value_set, ns);

  if(!value_set_elements.has_value() || value_set_elements->empty())
    return simplify_exprt::simplify_object_size(expr);

  std::optional<exprt> object_size;

  for(const auto &value_set_element : *value_set_elements)
  {
    if(!is_known_object(value_set_element))
      return simplify_exprt::simplify_object_size(expr);

    // The size of an object does not depend on the offset into it.  Only
    // objects of their own have a size: the back ends leave the size of the
    // null object and of integer addresses unconstrained.
    const exprt &root_object =
      to_object_descriptor_expr(value_set_element).root_object();
    if(
      root_object.id() != ID_symbol && root_object.id() != ID_string_constant &&
      root_object.id() != ID_array)
    {
      return simplify_exprt::simplify_object_size(expr);
    }

    auto this_object_size_opt = size_of_expr(root_object.type(), ns);
    if(!this_object_size_opt.has_value())
      return simplify_exprt::simplify_object_size(expr);

    exprt this_object_size = simplify_rec(*this_object_size_opt).expr;
    if(!object_size.has_value())
      object_size = std::move(this_object_size);
    else if(this_object_size != *object_size)
      return simplify_exprt::simplify_object_size(expr);
  }

  return changed(
    simplify_rec(typecast_exprt::conditional_cast(*object_size, expr.type())));
}

simplify_exprt::resultt<>
simplify_expr_with_value_sett::simplify_is_invalid_pointer(
  const unary_exprt &expr)
{
  const auto value_set_elements =
    pointer_value_set_elements(expr.op(), value_set, ns);

  // A pointer is invalid only if the value set has an unknown or invalid
  // element, or a failed symbol; the offset does not matter.
  if(
    !value_set_elements.has_value() || value_set_elements->empty() ||
    !std::all_of(
      value_set_elements->begin(), value_set_elements->end(), is_known_object))
  {
    return simplify_exprt::simplify_is_invalid_pointer(expr);
  }

  return changed(static_cast<exprt>(false_exprt{}));
}
