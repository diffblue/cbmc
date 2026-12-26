/*******************************************************************\

Module: Field-sensitive SSA

Author: Michael Tautschnig

\*******************************************************************/

#include "field_sensitivity.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/pointer_offset_size.h>

#include "goto_symex_state.h"
#include "simplify_expr_with_value_set.h"
#include "symex_target.h"

#include <optional>

#define ENABLE_ARRAY_FIELD_SENSITIVITY

exprt field_sensitivityt::apply(
  const namespacet &ns,
  goto_symex_statet &state,
  ssa_exprt ssa_expr,
  bool write) const
{
  if(write)
    return std::move(ssa_expr);
  else
    return get_fields(ns, state, ssa_expr, true);
}

std::optional<exprt> field_sensitivityt::apply_byte_extract_through_full_member(
  const namespacet &ns,
  goto_symex_statet &state,
  const byte_extract_exprt &be,
  const union_typet &union_type,
  bool write) const
{
  const auto union_size = pointer_offset_bits(union_type, ns);
  if(!union_size.has_value())
    return {};

  const auto is_byte_array = [&be](const typet &type)
  {
    if(type.id() != ID_array)
      return false;
    const typet &element = to_array_type(type).element_type();
    return (element.id() == ID_unsignedbv || element.id() == ID_signedbv) &&
           to_bitvector_type(element).get_width() == be.get_bits_per_byte();
  };

  const union_typet::componentt *full_member = nullptr;
  for(const auto &component : union_type.components())
  {
    if(pointer_offset_bits(component.type(), ns) != *union_size)
      continue;
    if(is_byte_array(component.type()))
    {
      full_member = &component;
      break;
    }
    if(full_member == nullptr)
      full_member = &component;
  }
  if(full_member == nullptr)
    return {};

  byte_extract_exprt new_be{
    be.id(),
    member_exprt{be.op(), full_member->get_name(), full_member->type()},
    be.offset(),
    be.get_bits_per_byte(),
    be.type()};
  return apply(ns, state, std::move(new_be), write);
}

std::optional<exprt> field_sensitivityt::apply_byte_extract_through_member(
  const namespacet &ns,
  goto_symex_statet &state,
  const byte_extract_exprt &be,
  const struct_union_typet::componentt &component,
  bool write) const
{
  ssa_exprt tmp = to_ssa_expr(be.op());
  bool was_l2 = !tmp.get_level_2().empty();
  tmp.remove_level_2();
  const member_exprt member{tmp.get_original_expr(), component};
  auto recursive_member =
    get_subexpression_at_offset(member, be.offset(), be.type(), ns);
  if(!recursive_member.has_value())
    return {};

  // We need to inspect the access path as the resulting expression may
  // involve index expressions. When array field sensitivity is disabled
  // or the size of the array that is indexed into is larger than
  // max_field_sensitivity_array_size then only the expression up to (but
  // excluding) said index expression can be turned into an ssa_exprt.
  exprt full_exprt = *recursive_member;
  exprt *for_ssa = &full_exprt;
  exprt *parent = for_ssa;
  while(parent->id() == ID_typecast)
    parent = &to_typecast_expr(*parent).op();
  while(parent->id() == ID_member || parent->id() == ID_index)
  {
    if(parent->id() == ID_member)
    {
      parent = &to_member_expr(*parent).compound();
    }
    else
    {
      parent = &to_index_expr(*parent).array();
#ifdef ENABLE_ARRAY_FIELD_SENSITIVITY
      if(
        !to_array_type(parent->type()).size().is_constant() ||
        numeric_cast_v<mp_integer>(
          to_constant_expr(to_array_type(parent->type()).size())) >
          max_field_sensitivity_array_size)
      {
        for_ssa = parent;
      }
#else
      for_ssa = parent;
#endif // ENABLE_ARRAY_FIELD_SENSITIVITY
    }
  }

  if(for_ssa->id() == ID_index || for_ssa->id() == ID_member)
  {
    tmp.type() = for_ssa->type();
    tmp.set_expression(*for_ssa);
    if(was_l2)
    {
      *for_ssa =
        apply(ns, state, state.rename(std::move(tmp), ns).get(), write);
    }
    else
      *for_ssa = apply(ns, state, std::move(tmp), write);

    return full_exprt;
  }
  else if(for_ssa->id() == ID_typecast)
  {
    if(was_l2)
    {
      *for_ssa = apply(ns, state, state.rename(*for_ssa, ns).get(), write);
    }
    else
      *for_ssa = apply(ns, state, std::move(*for_ssa), write);

    return full_exprt;
  }

  return {};
}

exprt field_sensitivityt::apply_byte_extract(
  const namespacet &ns,
  goto_symex_statet &state,
  const byte_extract_exprt &be,
  bool write) const
{
  if(be.op().type().id() != ID_union && be.op().type().id() != ID_union_tag)
    return be;

  const union_typet &union_type =
    be.op().type().id() == ID_union_tag
      ? ns.follow_tag(to_union_tag_type(be.op().type()))
      : to_union_type(be.op().type());

  // With a non-constant offset, decompose through a member that is as wide
  // as the union, so that field sensitivity can process the resulting
  // struct/array expression. This avoids materialising the full union as a
  // flat bitvector in the SMT encoding. The operand need not be an SSA
  // expression (e.g., it may be an index into an array of unions when array
  // field sensitivity is disabled).
  if(!be.offset().is_constant())
  {
    return apply_byte_extract_through_full_member(
             ns, state, be, union_type, write)
      .value_or(be);
  }

  // At a constant offset, an operand that is not an SSA expression is left
  // to the simplifier: constant propagation may have made it a byte_update
  // of a union constant, from which the simplifier extracts the value
  // written. A member expression around the operand would prevent this.
  if(!is_ssa_expr(be.op()))
    return be;

  for(const auto &component : union_type.components())
  {
    if(
      auto result =
        apply_byte_extract_through_member(ns, state, be, component, write))
    {
      return *result;
    }
  }

  // No member has a subexpression of the extracted type at this offset:
  // e.g. a pointer read from a union whose only member is a byte array
  // (libc++'s aligned_storage<N>::type, `union type { unsigned char
  // __data[N]; }', holding the object a std::function placed in it).
  // Extract from a member as wide as the union instead, whose fields hold
  // the bytes written. A byte array with more than
  // max_field_sensitivity_array_size elements is a single symbol, though,
  // so that the read value is not a constant then.
  return apply_byte_extract_through_full_member(
           ns, state, be, union_type, write)
    .value_or(be);
}

exprt field_sensitivityt::apply(
  const namespacet &ns,
  goto_symex_statet &state,
  exprt expr,
  bool write) const
{
  if(expr.id() != ID_address_of)
  {
    // A union read as a whole is represented by the fields of its widest
    // member (see get_fields), but a member of the union or a byte_extract
    // from it may map to the fields of another member, which
    // apply_byte_extract and the handling of member expressions below take
    // care of.
    const bool keep_union_operand =
      (expr.id() == ID_member || expr.id() == ID_byte_extract_little_endian ||
       expr.id() == ID_byte_extract_big_endian) &&
      is_ssa_expr(expr.operands().front()) &&
      (expr.operands().front().type().id() == ID_union ||
       expr.operands().front().type().id() == ID_union_tag);
    for(auto it = expr.operands().begin(); it != expr.operands().end(); ++it)
    {
      if(it != expr.operands().begin() || !keep_union_operand)
        *it = apply(ns, state, std::move(*it), write);
    }
  }

  if(!write && is_ssa_expr(expr))
  {
    return get_fields(ns, state, to_ssa_expr(expr), true);
  }
  else if(
    !write && expr.id() == ID_member &&
    to_member_expr(expr).struct_op().id() == ID_struct)
  {
    return simplify_opt(std::move(expr), state.value_set, ns);
  }
#ifdef ENABLE_ARRAY_FIELD_SENSITIVITY
  else if(
    !write && expr.id() == ID_index &&
    to_index_expr(expr).array().id() == ID_array)
  {
    return simplify_opt(std::move(expr), state.value_set, ns);
  }
#endif // ENABLE_ARRAY_FIELD_SENSITIVITY
  else if(expr.id() == ID_member)
  {
    // turn a member-of-an-SSA-expression into a single SSA expression, thus
    // encoding the member as an individual symbol rather than only the full
    // struct
    member_exprt &member = to_member_expr(expr);

    if(
      is_ssa_expr(member.struct_op()) &&
      (member.struct_op().type().id() == ID_struct ||
       member.struct_op().type().id() == ID_struct_tag ||
       member.struct_op().type().id() == ID_union ||
       member.struct_op().type().id() == ID_union_tag))
    {
      // place the entire member expression, not just the struct operand, in an
      // SSA expression
      ssa_exprt tmp = to_ssa_expr(member.struct_op());
      bool was_l2 = !tmp.get_level_2().empty();

      tmp.remove_level_2();
      member.struct_op() = tmp.get_original_expr();
      tmp.set_expression(member);
      if(was_l2)
        return apply(ns, state, state.rename(std::move(tmp), ns).get(), write);
      else
        return apply(ns, state, std::move(tmp), write);
    }
  }
  else if(
    !write && (expr.id() == ID_byte_extract_little_endian ||
               expr.id() == ID_byte_extract_big_endian))
  {
    return apply_byte_extract(ns, state, to_byte_extract_expr(expr), write);
  }
#ifdef ENABLE_ARRAY_FIELD_SENSITIVITY
  else if(expr.id() == ID_index)
  {
    // turn a index-of-an-SSA-expression into a single SSA expression, thus
    // encoding the index access into an array as an individual symbol rather
    // than only the full array
    index_exprt &index = to_index_expr(expr);
    if(should_simplify)
    {
      simplify_expr_with_value_sett{state.value_set, language_mode, ns}
        .simplify(index.index());
    }

    if(
      is_ssa_expr(index.array()) && index.array().type().id() == ID_array &&
      index.index().is_constant())
    {
      // place the entire index expression, not just the array operand, in an
      // SSA expression
      ssa_exprt tmp = to_ssa_expr(index.array());
      auto l2_index = state.rename(index.index(), ns).get();
      if(should_simplify)
      {
        simplify_expr_with_value_sett{state.value_set, language_mode, ns}
          .simplify(l2_index);
      }
      bool was_l2 = !tmp.get_level_2().empty();
      exprt l2_size =
        state.rename(to_array_type(index.array().type()).size(), ns).get();
      if(l2_size.is_nil() && index.array().id() == ID_symbol)
      {
        // In case the array type was incomplete, attempt to retrieve it from
        // the symbol table.
        const symbolt *array_from_symbol_table = ns.get_symbol_table().lookup(
          to_symbol_expr(index.array()).identifier());
        if(array_from_symbol_table != nullptr)
          l2_size = to_array_type(array_from_symbol_table->type).size();
      }

      if(
        l2_size.is_constant() &&
        numeric_cast_v<mp_integer>(to_constant_expr(l2_size)) <=
          max_field_sensitivity_array_size)
      {
        if(l2_index.is_constant())
        {
          // place the entire index expression, not just the array operand,
          // in an SSA expression
          ssa_exprt ssa_array = to_ssa_expr(index.array());
          ssa_array.remove_level_2();
          index.array() = ssa_array.get_original_expr();
          index.index() = l2_index;
          tmp.set_expression(index);
          if(was_l2)
          {
            return apply(
              ns, state, state.rename(std::move(tmp), ns).get(), write);
          }
          else
            return apply(ns, state, std::move(tmp), write);
        }
        else if(!write)
        {
          // Expand the array and return `{array[0]; array[1]; ...}[index]`
          exprt expanded_array =
            get_fields(ns, state, to_ssa_expr(index.array()), true);
          return index_exprt{std::move(expanded_array), index.index()};
        }
      }
    }
  }
#endif // ENABLE_ARRAY_FIELD_SENSITIVITY
  return expr;
}

void field_sensitivityt::assign_fields(
  const namespacet &ns,
  goto_symex_statet &state,
  const exprt &fields,
  const exprt &value,
  symex_targett &target,
  bool allow_pointer_unsoundness) const
{
  if(
    const auto fs_ssa =
      expr_try_dynamic_cast<field_sensitive_ssa_exprt>(fields))
  {
    // only assign the fields, as the symbols of structs, unions, and arrays as
    // a whole are not read (see field_sensitivityt::get_fields)
    const typet &type = fs_ssa->type();
    if(type.id() == ID_array)
    {
      for(std::size_t i = 0; i < fs_ssa->operands().size(); ++i)
      {
        assign_fields(
          ns,
          state,
          fs_ssa->operands()[i],
          simplify_opt(
            index_exprt{
              value,
              from_integer(i, to_array_type(type).index_type()),
              to_array_type(type).element_type()},
            state.value_set,
            ns),
          target,
          allow_pointer_unsoundness);
      }
      return;
    }

    const auto &components =
      (type.id() == ID_struct_tag || type.id() == ID_union_tag)
        ? ns.follow_tag(to_struct_or_union_tag_type(type)).components()
        : to_struct_union_type(type).components();
    PRECONDITION(fs_ssa->operands().size() == components.size());
    const bool is_union = type.id() == ID_union || type.id() == ID_union_tag;
    for(std::size_t i = 0; i < components.size(); ++i)
    {
      const exprt component_value =
        is_union
          ? make_byte_extract(
              value, from_integer(0, c_index_type()), components[i].type())
          : exprt{member_exprt{value, components[i]}};
      assign_fields(
        ns,
        state,
        fs_ssa->operands()[i],
        simplify_opt(component_value, state.value_set, ns),
        target,
        allow_pointer_unsoundness);
    }
  }
  else if(is_ssa_expr(fields))
  {
    const ssa_exprt l2_field =
      state
        .assignment(
          to_ssa_expr(fields), value, ns, true, true, allow_pointer_unsoundness)
        .get();
    target.assignment(
      state.guard.as_expr(),
      l2_field,
      l2_field,
      l2_field.get_original_expr(),
      value,
      state.source,
      symex_targett::assignment_typet::HIDDEN);
  }
}

void field_sensitivityt::initialize_union_members(
  const namespacet &ns,
  goto_symex_statet &state,
  const exprt &fields,
  symex_targett &target,
  bool allow_pointer_unsoundness) const
{
  const auto fs_ssa = expr_try_dynamic_cast<field_sensitive_ssa_exprt>(fields);
  if(!fs_ssa)
    return;

  const typet &type = fs_ssa->type();
  if(type.id() != ID_union && type.id() != ID_union_tag)
  {
    for(const auto &op : fs_ssa->operands())
      initialize_union_members(
        ns, state, op, target, allow_pointer_unsoundness);
    return;
  }

  const union_typet &union_type = type.id() == ID_union_tag
                                    ? ns.follow_tag(to_union_tag_type(type))
                                    : to_union_type(type);
  const auto widest = union_type.find_widest_union_component(ns);
  if(!widest.has_value())
    return;

  const auto &components = union_type.components();
  PRECONDITION(fs_ssa->operands().size() == components.size());

  // nested unions of the widest member need the same treatment first, as the
  // value of the widest member is read from their fields
  for(std::size_t i = 0; i < components.size(); ++i)
  {
    if(components[i].get_name() == widest->first.get_name())
    {
      initialize_union_members(
        ns, state, fs_ssa->operands()[i], target, allow_pointer_unsoundness);
    }
  }

  const exprt l2_union = state.rename(fs_ssa->get_object_ssa(), ns).get();
  const exprt union_value =
    is_ssa_expr(l2_union) ? get_fields(ns, state, to_ssa_expr(l2_union), true)
                          : l2_union;

  for(std::size_t i = 0; i < components.size(); ++i)
  {
    if(components[i].get_name() == widest->first.get_name())
      continue;

    assign_fields(
      ns,
      state,
      fs_ssa->operands()[i],
      simplify_opt(
        make_byte_extract(
          union_value, from_integer(0, c_index_type()), components[i].type()),
        state.value_set,
        ns),
      target,
      allow_pointer_unsoundness);
  }
}

std::optional<exprt> field_sensitivityt::union_value_from_widest_member(
  const namespacet &ns,
  goto_symex_statet &state,
  const ssa_exprt &ssa_expr) const
{
  const union_typet &union_type =
    ssa_expr.type().id() == ID_union_tag
      ? ns.follow_tag(to_union_tag_type(ssa_expr.type()))
      : to_union_type(ssa_expr.type());

  const auto union_size = pointer_offset_bits(union_type, ns);
  const auto widest = union_type.find_widest_union_component(ns);
  if(!widest.has_value() || !union_size.has_value())
    return {};

  ssa_exprt member_ssa = ssa_expr;
  const bool was_l2 = !member_ssa.get_level_2().empty();
  member_ssa.remove_level_2();
  member_ssa.set_expression(member_exprt{
    ssa_expr.get_original_expr(),
    widest->first.get_name(),
    widest->first.type()});
  exprt member_value = get_fields(ns, state, member_ssa, true);
  if(was_l2)
    member_value = state.rename(std::move(member_value), ns).get();

  if(widest->second == *union_size)
  {
    return union_exprt{
      widest->first.get_name(), std::move(member_value), ssa_expr.type()};
  }

  // The bytes beyond the widest member are not part of any member: take them
  // from the symbol of the union as a whole.
  return make_byte_update(
    ssa_expr, from_integer(0, c_index_type()), std::move(member_value));
}

exprt field_sensitivityt::get_fields(
  const namespacet &ns,
  goto_symex_statet &state,
  const ssa_exprt &ssa_expr,
  bool disjoined_fields_only,
  bool unions_through_widest_member) const
{
  if(
    disjoined_fields_only && unions_through_widest_member &&
    (ssa_expr.type().id() == ID_union || ssa_expr.type().id() == ID_union_tag))
  {
    if(auto value = union_value_from_widest_member(ns, state, ssa_expr))
      return *std::move(value);
    return ssa_expr;
  }

  if(
    ssa_expr.type().id() == ID_struct ||
    ssa_expr.type().id() == ID_struct_tag ||
    (!disjoined_fields_only && (ssa_expr.type().id() == ID_union ||
                                ssa_expr.type().id() == ID_union_tag)))
  {
    const struct_union_typet::componentst &components =
      (ssa_expr.type().id() == ID_struct_tag ||
       ssa_expr.type().id() == ID_union_tag)
        ? ns.follow_tag(to_struct_or_union_tag_type(ssa_expr.type()))
            .components()
        : to_struct_union_type(ssa_expr.type()).components();

    exprt::operandst fields;
    fields.reserve(components.size());

    const exprt &compound_op = ssa_expr.get_original_expr();

    for(const auto &comp : components)
    {
      ssa_exprt tmp = ssa_expr;
      bool was_l2 = !tmp.get_level_2().empty();
      tmp.remove_level_2();
      tmp.set_expression(
        member_exprt{compound_op, comp.get_name(), comp.type()});
      exprt field = get_fields(
        ns, state, tmp, disjoined_fields_only, unions_through_widest_member);
      if(was_l2)
      {
        fields.emplace_back(state.rename(std::move(field), ns).get());
      }
      else
        fields.emplace_back(std::move(field));
    }

    if(
      disjoined_fields_only && (ssa_expr.type().id() == ID_struct ||
                                ssa_expr.type().id() == ID_struct_tag))
    {
      return struct_exprt{std::move(fields), ssa_expr.type()};
    }
    else
      return field_sensitive_ssa_exprt{ssa_expr, std::move(fields)};
  }
#ifdef ENABLE_ARRAY_FIELD_SENSITIVITY
  else if(
    ssa_expr.type().id() == ID_array &&
    to_array_type(ssa_expr.type()).size().is_constant())
  {
    const mp_integer mp_array_size = numeric_cast_v<mp_integer>(
      to_constant_expr(to_array_type(ssa_expr.type()).size()));
    if(mp_array_size < 0 || mp_array_size > max_field_sensitivity_array_size)
      return ssa_expr;

    const array_typet &type = to_array_type(ssa_expr.type());
    const std::size_t array_size = numeric_cast_v<std::size_t>(mp_array_size);

    array_exprt::operandst elements;
    elements.reserve(array_size);

    const exprt &array = ssa_expr.get_original_expr();

    for(std::size_t i = 0; i < array_size; ++i)
    {
      const index_exprt index(array, from_integer(i, type.index_type()));
      ssa_exprt tmp = ssa_expr;
      bool was_l2 = !tmp.get_level_2().empty();
      tmp.remove_level_2();
      tmp.set_expression(index);
      exprt element = get_fields(
        ns, state, tmp, disjoined_fields_only, unions_through_widest_member);
      if(was_l2)
      {
        elements.emplace_back(state.rename(std::move(element), ns).get());
      }
      else
        elements.emplace_back(std::move(element));
    }

    if(disjoined_fields_only)
      return array_exprt(std::move(elements), type);
    else
      return field_sensitive_ssa_exprt{ssa_expr, std::move(elements)};
  }
#endif // ENABLE_ARRAY_FIELD_SENSITIVITY
  else
    return ssa_expr;
}

void field_sensitivityt::field_assignments(
  const namespacet &ns,
  goto_symex_statet &state,
  const ssa_exprt &lhs,
  const exprt &rhs,
  symex_targett &target,
  bool allow_pointer_unsoundness) const
{
  const exprt lhs_fs = get_fields(ns, state, lhs, false);

  if(lhs != lhs_fs)
  {
    field_assignments_rec(
      ns, state, lhs_fs, rhs, target, allow_pointer_unsoundness);
    // Erase the composite symbol from our working state. Note that we need to
    // have it in the propagation table and the value set while doing the field
    // assignments, thus we cannot skip putting it in there above.
    if(is_divisible(lhs, true))
    {
      state.propagation.erase_if_exists(lhs.identifier());
      state.value_set.erase_symbol(lhs, ns);
    }
  }
}

/// Assign to the individual fields \p lhs_fs of a non-expanded symbol \p lhs.
/// This is required whenever prior steps have updated the full object rather
/// than individual fields, e.g., in case of assignments to an array at an
/// unknown index.
/// \param ns: a namespace to resolve type symbols/tag types
/// \param state: symbolic execution state
/// \param lhs_fs: expanded symbol
/// \param ssa_rhs: right-hand-side value to assign
/// \param target: symbolic execution equation store
/// \param allow_pointer_unsoundness: allow pointer unsoundness
void field_sensitivityt::field_assignments_rec(
  const namespacet &ns,
  goto_symex_statet &state,
  const exprt &lhs_fs,
  const exprt &ssa_rhs,
  symex_targett &target,
  bool allow_pointer_unsoundness) const
{
  if(is_ssa_expr(lhs_fs))
  {
    const ssa_exprt &l1_lhs = to_ssa_expr(lhs_fs);
    const ssa_exprt ssa_lhs =
      state
        .assignment(l1_lhs, ssa_rhs, ns, true, true, allow_pointer_unsoundness)
        .get();

    // do the assignment
    target.assignment(
      state.guard.as_expr(),
      ssa_lhs,
      ssa_lhs,
      ssa_lhs.get_original_expr(),
      ssa_rhs,
      state.source,
      symex_targett::assignment_typet::STATE);
    // Erase the composite symbol from our working state. Note that we need to
    // have it in the propagation table and the value set while doing the field
    // assignments, thus we cannot skip putting it in there above.
    if(is_divisible(l1_lhs, true))
    {
      state.propagation.erase_if_exists(l1_lhs.identifier());
      state.value_set.erase_symbol(l1_lhs, ns);
    }
  }
  else if(
    ssa_rhs.type().id() == ID_struct || ssa_rhs.type().id() == ID_struct_tag)
  {
    const struct_typet &type =
      ssa_rhs.type().id() == ID_struct_tag
        ? ns.follow_tag(to_struct_tag_type(ssa_rhs.type()))
        : to_struct_type(ssa_rhs.type());
    const struct_union_typet::componentst &components = type.components();

    PRECONDITION(
      components.empty() ||
      (lhs_fs.has_operands() && lhs_fs.operands().size() == components.size()));

    exprt::operandst::const_iterator fs_it = lhs_fs.operands().begin();
    for(const auto &comp : components)
    {
      const exprt member_rhs = apply(
        ns,
        state,
        simplify_opt(
          member_exprt{ssa_rhs, comp.get_name(), comp.type()},
          state.value_set,
          ns),
        false);

      const exprt &member_lhs = *fs_it;
      if(
        auto fs_ssa =
          expr_try_dynamic_cast<field_sensitive_ssa_exprt>(member_lhs))
      {
        field_assignments_rec(
          ns,
          state,
          fs_ssa->get_object_ssa(),
          member_rhs,
          target,
          allow_pointer_unsoundness);
      }

      field_assignments_rec(
        ns, state, member_lhs, member_rhs, target, allow_pointer_unsoundness);
      ++fs_it;
    }
  }
  else if(
    ssa_rhs.type().id() == ID_union || ssa_rhs.type().id() == ID_union_tag)
  {
    const union_typet &type =
      ssa_rhs.type().id() == ID_union_tag
        ? ns.follow_tag(to_union_tag_type(ssa_rhs.type()))
        : to_union_type(ssa_rhs.type());
    const struct_union_typet::componentst &components = type.components();

    PRECONDITION(
      components.empty() ||
      (lhs_fs.has_operands() && lhs_fs.operands().size() == components.size()));

    exprt::operandst::const_iterator fs_it = lhs_fs.operands().begin();
    for(const auto &comp : components)
    {
      const exprt member_rhs = apply(
        ns,
        state,
        simplify_opt(
          make_byte_extract(
            ssa_rhs, from_integer(0, c_index_type()), comp.type()),
          state.value_set,
          ns),
        false);

      const exprt &member_lhs = *fs_it;
      if(
        auto fs_ssa =
          expr_try_dynamic_cast<field_sensitive_ssa_exprt>(member_lhs))
      {
        field_assignments_rec(
          ns,
          state,
          fs_ssa->get_object_ssa(),
          member_rhs,
          target,
          allow_pointer_unsoundness);
      }

      field_assignments_rec(
        ns, state, member_lhs, member_rhs, target, allow_pointer_unsoundness);
      ++fs_it;
    }
  }
#ifdef ENABLE_ARRAY_FIELD_SENSITIVITY
  else if(const auto &type = type_try_dynamic_cast<array_typet>(ssa_rhs.type()))
  {
    const std::size_t array_size =
      numeric_cast_v<std::size_t>(to_constant_expr(type->size()));
    PRECONDITION(lhs_fs.operands().size() == array_size);

    if(array_size > max_field_sensitivity_array_size)
      return;

    exprt::operandst::const_iterator fs_it = lhs_fs.operands().begin();
    for(std::size_t i = 0; i < array_size; ++i)
    {
      const exprt index_rhs = apply(
        ns,
        state,
        simplify_opt(
          index_exprt{ssa_rhs, from_integer(i, type->index_type())},
          state.value_set,
          ns),
        false);

      const exprt &index_lhs = *fs_it;
      if(
        auto fs_ssa =
          expr_try_dynamic_cast<field_sensitive_ssa_exprt>(index_lhs))
      {
        field_assignments_rec(
          ns,
          state,
          fs_ssa->get_object_ssa(),
          index_rhs,
          target,
          allow_pointer_unsoundness);
      }

      field_assignments_rec(
        ns, state, index_lhs, index_rhs, target, allow_pointer_unsoundness);
      ++fs_it;
    }
  }
#endif // ENABLE_ARRAY_FIELD_SENSITIVITY
  else if(lhs_fs.has_operands())
  {
    PRECONDITION(
      ssa_rhs.has_operands() &&
      lhs_fs.operands().size() == ssa_rhs.operands().size());

    exprt::operandst::const_iterator fs_it = lhs_fs.operands().begin();
    for(const exprt &op : ssa_rhs.operands())
    {
      if(auto fs_ssa = expr_try_dynamic_cast<field_sensitive_ssa_exprt>(*fs_it))
      {
        field_assignments_rec(
          ns,
          state,
          fs_ssa->get_object_ssa(),
          op,
          target,
          allow_pointer_unsoundness);
      }

      field_assignments_rec(
        ns, state, *fs_it, op, target, allow_pointer_unsoundness);
      ++fs_it;
    }
  }
  else
  {
    UNREACHABLE;
  }
}

bool field_sensitivityt::is_divisible(
  const ssa_exprt &expr,
  bool disjoined_fields_only) const
{
  if(expr.type().id() == ID_struct || expr.type().id() == ID_struct_tag)
    return true;

#ifdef ENABLE_ARRAY_FIELD_SENSITIVITY
  if(
    expr.type().id() == ID_array &&
    to_array_type(expr.type()).size().is_constant() &&
    numeric_cast_v<mp_integer>(to_constant_expr(
      to_array_type(expr.type()).size())) <= max_field_sensitivity_array_size)
  {
    return true;
  }
#endif

  if(
    !disjoined_fields_only &&
    (expr.type().id() == ID_union || expr.type().id() == ID_union_tag))
  {
    return true;
  }

  return false;
}

exprt field_sensitivityt::simplify_opt(
  exprt e,
  const value_sett &value_set,
  const namespacet &ns) const
{
  if(!should_simplify)
    return e;

  simplify_expr_with_value_sett{value_set, language_mode, ns}.simplify(e);
  return e;
}
