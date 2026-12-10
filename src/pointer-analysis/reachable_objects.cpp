/*******************************************************************\

Module: Objects reachable from a set of pointers

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Objects reachable from a set of pointers

#include "reachable_objects.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/symbol_table_base.h>

#include <algorithm>
#include <set>

/// \return True iff objects of type \p type can be assigned a value as a
///   whole.
static bool is_complete_type(const typet &type, const namespacet &ns)
{
  if(type.id() == ID_code || type.id() == ID_empty)
    return false;
  if(type.id() == ID_array)
  {
    const array_typet &array_type = to_array_type(type);
    return array_type.size().is_not_nil() &&
           is_complete_type(array_type.element_type(), ns);
  }
  if(type.id() == ID_struct_tag || type.id() == ID_union_tag)
    return !ns.follow_tag(to_struct_or_union_tag_type(type)).is_incomplete();
  return true;
}

/// \return True iff \p type is a pointer to data.
static bool is_data_pointer(const typet &type)
{
  return type.id() == ID_pointer &&
         to_pointer_type(type).base_type().id() != ID_code;
}

/// Appends to \p dest the pointers to data within \p lvalue: \p lvalue itself,
/// the members of structs and unions, and the elements of arrays (represented
/// by the element with index 0, as the pointer analyses do not distinguish
/// elements).
static void collect_pointer_lvalues(
  const exprt &lvalue,
  const namespacet &ns,
  std::vector<exprt> &dest)
{
  const typet &type = lvalue.type();
  if(is_data_pointer(type))
    dest.push_back(lvalue);
  else if(type.id() == ID_struct_tag || type.id() == ID_union_tag)
  {
    const struct_union_typet &struct_union_type =
      ns.follow_tag(to_struct_or_union_tag_type(type));
    if(struct_union_type.is_incomplete())
      return;
    for(const auto &component : struct_union_type.components())
      collect_pointer_lvalues(member_exprt{lvalue, component}, ns, dest);
  }
  else if(type.id() == ID_array)
  {
    collect_pointer_lvalues(
      index_exprt{lvalue, from_integer(0, c_index_type())}, ns, dest);
  }
}

reachable_objectst find_reachable_objects(
  const std::vector<exprt> &root_pointers,
  const std::vector<exprt> &root_objects,
  const get_pointer_targetst &get_targets,
  const namespacet &ns)
{
  reachable_objectst result;

  std::set<exprt> objects_seen;
  // an object is traversed once for each type it is reached with
  std::set<std::pair<exprt, typet>> traversed;
  std::vector<exprt> worklist;

  auto add_object = [&](const exprt &object, const exprt &view)
  {
    if(objects_seen.insert(object).second)
      result.objects.push_back(object);
    if(traversed.insert({object, view.type()}).second)
      worklist.push_back(view);
  };

  auto follow = [&](const exprt &pointer)
  {
    const typet &base_type = to_pointer_type(pointer.type()).base_type();
    for(const auto &target : get_targets(pointer))
    {
      if(target.id() == ID_unknown)
      {
        result.has_unknown_targets = true;
        continue;
      }
      if(target.id() != ID_object_descriptor)
        continue;
      const exprt &root = to_object_descriptor_expr(target).root_object();
      if(
        root.id() == ID_null_object || root.id() == ID_integer_address ||
        root.id() == ID_string_constant || root.id() == ID_constant ||
        root.type().id() == ID_code)
      {
        continue;
      }
      // Traverse the object directly if it is a symbol of the type it is
      // accessed with, and through the pointer otherwise.
      if(root.id() == ID_symbol && root.type() == base_type)
        add_object(root, root);
      else if(base_type.id() == ID_empty)
        add_object(root, root);
      else
        add_object(root, dereference_exprt{pointer});
    }
  };

  for(const auto &object : root_objects)
    add_object(object, object);
  for(const auto &pointer : root_pointers)
  {
    if(is_data_pointer(pointer.type()))
      follow(pointer);
  }

  while(!worklist.empty())
  {
    const exprt view = worklist.back();
    worklist.pop_back();

    std::vector<exprt> pointers;
    collect_pointer_lvalues(view, ns, pointers);
    for(const auto &pointer : pointers)
    {
      result.pointers.push_back(pointer);
      follow(pointer);
    }
  }

  return result;
}

/// \return True iff \p symbol is an object that CPROVER uses internally, for
///   example for the bookkeeping of dynamic memory. Objects of the C library
///   model that stand for state that the program can access are not internal,
///   although their names start with `__CPROVER_`: `errno`, the result of
///   `getpwnam` and `getpwuid`, and the floating-point control word of
///   `_controlfp`.
static bool is_internal_object(const symbolt &symbol)
{
  static const std::set<irep_idt> program_state = {
    CPROVER_PREFIX "errno",
    CPROVER_PREFIX "passwd",
    CPROVER_PREFIX "fpu_control_word"};
  if(program_state.count(symbol.name) != 0)
    return false;
  return symbol.name.starts_with(CPROVER_PREFIX) ||
         symbol.base_name.starts_with(CPROVER_PREFIX);
}

std::vector<symbol_exprt> static_lifetime_objects(
  const symbol_table_baset &symbol_table,
  const namespacet &ns)
{
  std::vector<symbol_exprt> result;
  for(const auto &entry : symbol_table.symbols)
  {
    const symbolt &symbol = entry.second;
    if(
      symbol.is_static_lifetime && !symbol.is_type && !symbol.is_macro &&
      symbol.is_lvalue && is_complete_type(symbol.type, ns) &&
      !is_internal_object(symbol))
    {
      result.push_back(symbol.symbol_expr());
    }
  }

  std::sort(
    result.begin(),
    result.end(),
    [](const symbol_exprt &a, const symbol_exprt &b)
    { return id2string(a.get_identifier()) < id2string(b.get_identifier()); });

  return result;
}

bool is_generic_pointer(const typet &type)
{
  const typet &base = to_pointer_type(type).base_type();
  return base.id() == ID_empty ||
         ((base.id() == ID_signedbv || base.id() == ID_unsignedbv) &&
          to_bitvector_type(base).get_width() == 8);
}

bool is_compatible_pointer(const typet &location, const typet &candidate)
{
  return to_pointer_type(location).base_type() ==
           to_pointer_type(candidate).base_type() ||
         is_generic_pointer(location) || is_generic_pointer(candidate);
}

/// \return The size of the objects that pointers of type \p type point to:
///   1 for `void *` and for pointers to objects of unknown size.
static mp_integer pointee_size(const typet &type, const namespacet &ns)
{
  const typet &base_type = to_pointer_type(type).base_type();
  if(base_type.id() == ID_empty)
    return 1;
  const auto size = pointer_offset_size(base_type, ns);
  return size.has_value() && *size > bytest{0} ? size->get() : mp_integer{1};
}

/// \return True iff \p object may contain more than one object of
///   \p element_size bytes, or its size is not known.
static bool is_larger_than(
  const exprt &object,
  const mp_integer &element_size,
  const namespacet &ns)
{
  const auto size = pointer_offset_size(object.type(), ns);
  return !size.has_value() || size->get() > element_size;
}

exprt reachable_pointer_value(
  const exprt &pointer,
  const reachable_objectst &reachable,
  const get_pointer_targetst &get_targets,
  const namespacet &ns,
  bool include_previous_value)
{
  const typet &type = pointer.type();
  const nondet_symbol_exprt choice{"value_set::havoc_reachable", bool_typet{}};

  // The statement may also store pointers to other positions within objects
  // larger than the pointer's target type (pointer arithmetic, interior
  // pointers): these are pointers with an unknown offset.
  const mp_integer element_size = pointee_size(type, ns);
  const typet char_pointer = pointer_type(char_type());
  auto moved = [&type, &char_pointer](const exprt &candidate)
  {
    return typecast_exprt::conditional_cast(
      plus_exprt{
        typecast_exprt::conditional_cast(candidate, char_pointer),
        nondet_symbol_exprt{
          "value_set::havoc_reachable_offset", signed_size_type()}},
      type);
  };

  std::vector<exprt> candidates;
  for(const auto &object : reachable.objects)
  {
    exprt address =
      object.type().id() == ID_array
        ? address_of_exprt{index_exprt{object, from_integer(0, c_index_type())}}
        : address_of_exprt{object};
    if(is_compatible_pointer(type, address.type()))
    {
      // Value sets with this many objects make the analyses slow (each of
      // the pointers may point to each of the objects); an unknown target is
      // a sound and compact alternative.
      if(candidates.size() == max_reachable_pointer_candidates)
      {
        const exprt unknown{ID_unknown, type};
        return include_previous_value ? if_exprt{choice, pointer, unknown}
                                      : unknown;
      }
      if(is_larger_than(object, element_size, ns))
        candidates.push_back(moved(address));
      else
        candidates.push_back(typecast_exprt::conditional_cast(address, type));
    }
  }

  exprt value = null_pointer_exprt{to_pointer_type(type)};
  for(auto it = candidates.rbegin(); it != candidates.rend(); ++it)
    value = if_exprt{choice, *it, value};

  // the previous value, possibly moved within the objects it points to
  std::set<exprt> moved_targets;
  for(const auto &target : get_targets(pointer))
  {
    if(target.id() != ID_object_descriptor)
      continue;
    const exprt &root = to_object_descriptor_expr(target).root_object();
    if(
      root.id() != ID_null_object && is_larger_than(root, element_size, ns) &&
      moved_targets.insert(root).second)
    {
      value = if_exprt{choice, moved(address_of_exprt{root}), value};
    }
  }

  return include_previous_value ? if_exprt{choice, pointer, value} : value;
}
