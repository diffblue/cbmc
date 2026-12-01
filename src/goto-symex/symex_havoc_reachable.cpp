/*******************************************************************\

Module: Symbolic Execution of havoc_reachable

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Symbolic execution of the havoc_reachable statement, which assigns
/// nondeterministic values to all objects reachable from a set of pointers

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/pointer_predicates.h>
#include <util/std_code.h>

#include <pointer-analysis/reachable_objects.h>

#include "goto_symex.h"
#include "path_storage.h"

#include <algorithm>
#include <set>
#include <unordered_map>
#include <unordered_set>

/// The maximum number of candidate values of a pointer stored in a havocked
/// object.
static const std::size_t max_pointer_candidates = 64;

/// The maximum number of elements of an array whose pointer elements are
/// restricted to candidate values.
static const std::size_t max_array_elements = 64;

/// \return The identifier of the (L1-renamed) object \p object, or the empty
///   identifier if \p object is not a symbol.
static irep_idt object_identifier(const exprt &object)
{
  if(is_ssa_expr(object))
    return remove_level_2(to_ssa_expr(object)).get_identifier();
  if(object.id() == ID_symbol)
    return to_symbol_expr(object).get_identifier();
  return {};
}

/// \return The identifier of the object that the value set entry with
///   identifier \p identifier belongs to: field-sensitive SSA identifiers
///   append "..component" and "[[index]]" to the identifier of the object.
static irep_idt entry_object_identifier(const irep_idt &identifier)
{
  const std::string &s = id2string(identifier);
  const std::size_t pos = std::min(s.find(".."), s.find("[["));
  return pos == std::string::npos ? identifier : irep_idt{s.substr(0, pos)};
}

/// \return True iff objects of type \p type cannot be modified.
static bool is_constant_type(const typet &type)
{
  if(type.get_bool(ID_C_constant))
    return true;
  if(type.id() == ID_array)
    return is_constant_type(to_array_type(type).element_type());
  return false;
}

/// \return True iff \p type is a pointer to data.
static bool is_data_pointer(const typet &type)
{
  return type.id() == ID_pointer &&
         to_pointer_type(type).base_type().id() != ID_code;
}

/// \return True iff objects of type \p type contain pointers to data.
static bool contains_data_pointer(const typet &type, const namespacet &ns)
{
  if(is_data_pointer(type))
    return true;
  if(type.id() == ID_array)
    return contains_data_pointer(to_array_type(type).element_type(), ns);
  if(type.id() == ID_struct_tag || type.id() == ID_union_tag)
  {
    const struct_union_typet &struct_union_type =
      ns.follow_tag(to_struct_or_union_tag_type(type));
    for(const auto &component : struct_union_type.components())
    {
      if(contains_data_pointer(component.type(), ns))
        return true;
    }
  }
  return false;
}

/// Splits \p lvalue into the pointers to data it contains (\p pointers) and
/// the remaining parts (\p others), descending into structs and into arrays
/// of constant size that contain pointers. Unions and other arrays that
/// contain pointers are not split, and are added to \p others.
static void split_lvalue(
  const exprt &lvalue,
  const namespacet &ns,
  std::vector<exprt> &pointers,
  std::vector<exprt> &others)
{
  const typet &type = lvalue.type();
  if(is_data_pointer(type))
    pointers.push_back(lvalue);
  else if(!contains_data_pointer(type, ns))
    others.push_back(lvalue);
  else if(type.id() == ID_struct_tag)
  {
    for(const auto &component :
        ns.follow_tag(to_struct_tag_type(type)).components())
    {
      split_lvalue(member_exprt{lvalue, component}, ns, pointers, others);
    }
  }
  else if(type.id() == ID_array)
  {
    const auto size = numeric_cast<mp_integer>(to_array_type(type).size());
    if(!size.has_value() || *size > max_array_elements)
    {
      others.push_back(lvalue);
      return;
    }
    for(mp_integer i = 0; i < *size; ++i)
    {
      split_lvalue(
        index_exprt{lvalue, from_integer(i, c_index_type())},
        ns,
        pointers,
        others);
    }
  }
  else
    others.push_back(lvalue);
}

/// \return The type of the part of an object of type \p type that \p path
///   denotes, where \p path is a sequence of "..component" and "[[index]]"
///   (as in field-sensitive SSA identifiers) and ".component" and "[]" (as in
///   value set suffixes), or nullptr if \p path cannot be resolved.
static const typet *
type_of_path(const typet &type, const std::string &path, const namespacet &ns)
{
  const typet *current = &type;
  std::size_t pos = 0;
  while(pos < path.size())
  {
    if(path.compare(pos, 2, "[]") == 0 || path.compare(pos, 2, "[[") == 0)
    {
      if(current->id() != ID_array)
        return nullptr;
      const std::size_t end =
        path.compare(pos, 2, "[]") == 0 ? pos + 2 : path.find("]]", pos) + 2;
      if(end < pos + 2)
        return nullptr;
      current = &to_array_type(*current).element_type();
      pos = end;
    }
    else if(path[pos] == '.')
    {
      const std::size_t start =
        path.compare(pos, 2, "..") == 0 ? pos + 2 : pos + 1;
      std::size_t end = start;
      while(end < path.size() && path[end] != '.' && path[end] != '[')
        ++end;
      if(current->id() != ID_struct_tag && current->id() != ID_union_tag)
      {
        return nullptr;
      }
      const struct_union_typet &struct_union_type =
        ns.follow_tag(to_struct_or_union_tag_type(*current));
      const irep_idt name = path.substr(start, end - start);
      if(!struct_union_type.has_component(name))
        return nullptr;
      current = &struct_union_type.get_component(name).type();
      pos = end;
    }
    else
      return nullptr;
  }
  return current;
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

/// \return The size of the largest object that a pointer with value set
///   \p targets may point into (ignoring null), or an empty optional if that
///   is not known.
static std::optional<mp_integer>
largest_target(const std::vector<exprt> &targets, const namespacet &ns)
{
  mp_integer result = 0;
  for(const auto &target : targets)
  {
    if(target.id() != ID_object_descriptor)
      return {};
    const exprt &root = to_object_descriptor_expr(target).root_object();
    if(root.id() == ID_null_object)
      continue;
    if(root.id() == ID_integer_address)
      return {};
    const auto size = pointer_offset_size(root.type(), ns);
    if(!size.has_value())
      return {};
    result = std::max(result, size->get());
  }
  return result;
}

/// \return A condition under which \p pointer, obtained by adding \p offset
///   bytes to a pointer, points into an object (not null) such that an object
///   of \p element_size bytes fits at that position.
static exprt
fits(const exprt &pointer, const exprt &offset, const mp_integer &element_size)
{
  const typet &type = offset.type();
  const exprt position = pointer_offset_exprt{pointer, type};
  const exprt size =
    typecast_exprt{object_size_exprt{pointer, size_type()}, type};
  return and_exprt{
    {not_exprt{equal_exprt{
       pointer_object(pointer),
       pointer_object(null_pointer_exprt{to_pointer_type(pointer.type())})}},
     // the offset is small enough not to wrap around
     binary_relation_exprt{offset, ID_le, size},
     binary_relation_exprt{offset, ID_ge, unary_minus_exprt{size}},
     binary_relation_exprt{position, ID_ge, from_integer(0, type)},
     binary_relation_exprt{
       plus_exprt{position, from_integer(element_size, type)}, ID_le, size}}};
}

void goto_symext::symex_havoc_reachable(statet &state, const codet &code)
{
  const source_locationt &source_location = state.source.pc->source_location();

  // the objects reachable, in the order they are found
  std::vector<exprt> objects;
  std::unordered_set<irep_idt> known;
  bool unknown_target = false;

  auto add_object = [&objects, &known](const exprt &object)
  {
    if(known.insert(object_identifier(object)).second)
      objects.push_back(object);
  };

  auto add_target = [&add_object, &unknown_target](const exprt &target)
  {
    if(target.id() == ID_unknown)
    {
      unknown_target = true;
      return;
    }
    if(target.id() != ID_object_descriptor)
      return;
    const exprt &root = to_object_descriptor_expr(target).root_object();
    if(root.id() == ID_symbol && root.type().id() != ID_code)
      add_object(root);
    else if(
      root.id() != ID_null_object && root.id() != ID_integer_address &&
      root.id() != ID_string_constant && root.id() != ID_constant &&
      root.type().id() != ID_code)
    {
      unknown_target = true;
    }
  };

  // the objects the operands point to
  for(const auto &operand : code.operands())
  {
    if(operand.type().id() != ID_pointer)
      continue;
    const exprt pointer =
      state.rename<L1>(clean_expr(operand, state, false), ns).get();
    for(const auto &target : state.value_set.get_value_set(pointer, ns))
      add_target(target);
  }

  // the objects that can be named, and the address-taken local variables of
  // all functions on the call stack
  if(code.get_bool(ID_arbitrary_memory))
  {
    for(const auto &object : static_lifetime_objects(outer_symbol_table, ns))
      add_object(state.rename<L1>(object, ns).get());

    for(const auto &frame : state.call_stack())
    {
      std::vector<ssa_exprt> locals;
      for(const irep_idt &l1_identifier : frame.local_objects)
      {
        const auto entry = state.get_level2().current_names.find(l1_identifier);
        if(
          entry.has_value() &&
          path_storage.dirty(entry->get().first.get_object_name()))
        {
          locals.push_back(entry->get().first);
        }
      }
      std::sort(
        locals.begin(),
        locals.end(),
        [](const ssa_exprt &a, const ssa_exprt &b) {
          return id2string(a.get_identifier()) < id2string(b.get_identifier());
        });
      for(const auto &local : locals)
        add_object(local);
    }
  }

  // the closure: the objects pointers stored in reachable objects point to
  {
    value_sett::valuest::viewt view;
    state.value_set.values.get_view(view);
    std::unordered_map<irep_idt, std::vector<const value_sett::entryt *>>
      entries;
    for(const auto &item : view)
      entries[entry_object_identifier(item.second.identifier)].push_back(
        &item.second);

    // the maps of targets visited so far, which pointers assigned an
    // arbitrary value share
    std::set<std::pair<const value_sett::object_map_dt *, bool>> visited;

    for(std::size_t i = 0; i < objects.size(); ++i)
    {
      const auto it = entries.find(object_identifier(objects[i]));
      if(it == entries.end())
        continue;
      const std::string object_id = id2string(it->first);
      for(const auto *entry : it->second)
      {
        // an unknown value of a non-pointer part of the object is no
        // unknown pointer target
        const typet *type = type_of_path(
          objects[i].type(),
          id2string(entry->identifier).substr(object_id.size()) + entry->suffix,
          ns);
        const bool is_pointer = type == nullptr || type->id() == ID_pointer;
        if(!visited.insert({&entry->object_map.read(), is_pointer}).second)
          continue;
        for(const auto &target : entry->object_map.read())
        {
          const exprt target_expr = state.value_set.to_expr(target);
          if(is_pointer || target_expr.id() != ID_unknown)
            add_target(target_expr);
        }
      }
    }
  }

  std::vector<exprt> havocked;
  for(const auto &object : objects)
  {
    if(!is_constant_type(object.type()))
      havocked.push_back(object);
  }

  // Split the objects into the pointers they contain and the remaining
  // parts. Assigning a nondeterministic pointer would make its value set
  // contain every object in the value set (which is costly to compute, and
  // imprecise), so the pointers are assigned a nondeterministic choice among
  // candidate values instead.
  std::vector<exprt> pointers, others;
  for(const auto &object : havocked)
    split_lvalue(object, ns, pointers, others);

  // Use the symbols that field-sensitive symbolic execution has for these
  // parts: reading a member or an element of the expression of a whole object
  // would expand all fields of that object, for each part.
  for(auto &pointer : pointers)
    pointer =
      state.field_sensitivity.apply(ns, state, std::move(pointer), true);
  for(auto &other : others)
    other = state.field_sensitivity.apply(ns, state, std::move(other), true);

  // Fresh temporaries. get_fresh_aux_symbol would search the symbol table for
  // each of the (possibly many) temporaries.
  auto new_temporary = [this, &state, &source_location](
                         const std::string &prefix, const typet &type)
  {
    const std::string base_name =
      prefix + "$" + std::to_string(path_storage.havoc_reachable_temporaries++);
    auxiliary_symbolt symbol{
      "symex::havoc_reachable::" + base_name, type, language_mode};
    symbol.base_name = base_name;
    symbol.location = source_location;
    const symbol_exprt symbol_expr = symbol.symbol_expr();
    const bool inserted = state.symbol_table.insert(std::move(symbol)).second;
    CHECK_RETURN(inserted);
    return symbol_expr;
  };

  // record the pointers stored in the objects before changing them
  std::vector<exprt> candidates;
  for(const auto &pointer : pointers)
  {
    const symbol_exprt old_value = new_temporary("old_pointer", pointer.type());
    symex_assign(state, old_value, pointer);
    candidates.push_back(old_value);
  }
  for(const auto &object : objects)
  {
    if(object.type().id() == ID_array)
    {
      candidates.push_back(
        address_of_exprt{index_exprt{object, from_integer(0, c_index_type())}});
    }
    else
      candidates.push_back(address_of_exprt{object});
  }

  // the parts that are not pointers
  for(const auto &other : others)
  {
    symex_assign(
      state, other, side_effect_expr_nondett{other.type(), source_location});
  }

  // The size of the largest object each candidate may point into, computed
  // on demand: the value sets of the previous values may be large.
  std::vector<std::optional<std::optional<mp_integer>>> extents(
    candidates.size());
  auto extent = [&](const exprt *candidate) -> const std::optional<mp_integer> &
  {
    const std::size_t i = candidate - candidates.data();
    if(!extents[i].has_value())
    {
      if(i < pointers.size())
      {
        extents[i] = largest_target(
          state.value_set.get_value_set(
            state.rename<L1>(candidates[i], ns).get(), ns),
          ns);
      }
      else
      {
        const auto size =
          pointer_offset_size(objects[i - pointers.size()].type(), ns);
        extents[i] = size.has_value() ? std::optional<mp_integer>{size->get()}
                                      : std::nullopt;
      }
    }
    return *extents[i];
  };

  // a choice among the candidates in movable, plus offset bytes
  auto move_pointer = [this, &source_location](
                        const std::vector<const exprt *> &movable,
                        const exprt &offset,
                        const typet &type)
  {
    const typet char_pointer = pointer_type(char_type());
    exprt base =
      typecast_exprt::conditional_cast(*movable.back(), char_pointer);
    for(auto it = std::next(movable.rbegin()); it != movable.rend(); ++it)
    {
      base = if_exprt{
        path_storage.build_symex_nondet(bool_typet{}, source_location),
        typecast_exprt::conditional_cast(**it, char_pointer),
        std::move(base)};
    }
    return typecast_exprt::conditional_cast(
      plus_exprt{std::move(base), offset}, type);
  };

  // An arbitrary pointer: a temporary that is never assigned, and hence
  // unconstrained, whose value set is that of a nondeterministic pointer (any
  // object in the value set, or null). Assigning a nondeterministic pointer
  // instead would compute this value set anew for each pointer, visiting the
  // value sets of all pointers assigned before: the time would grow
  // quadratically with the number of such pointers. Instead, the value set is
  // computed once per statement, and shared.
  std::optional<exprt> any_pointer;
  auto arbitrary_pointer = [&](const typet &type)
  {
    if(!any_pointer.has_value())
    {
      const typet void_pointer = pointer_type(empty_typet{});
      any_pointer =
        state.rename<L1>(new_temporary("any_pointer", void_pointer), ns).get();
      state.value_set.assign(
        *any_pointer,
        nondet_symbol_exprt{"symex::havoc_reachable::any", void_pointer},
        ns,
        true,
        false);
    }
    const symbol_exprt result = new_temporary("arbitrary_pointer", type);
    state.value_set.assign(
      state.rename<L1>(result, ns).get(), *any_pointer, ns, true, false);
    return result;
  };

  // The statement may store any pointer it can obtain: the pointers stored
  // in the reachable objects, or the addresses of these objects, possibly
  // with an offset. Restricting the pointers to these values (or null) keeps
  // the value sets, and hence dereferencing, precise. The offset is
  // nondeterministic, but must leave room for an object of the pointer's
  // target type: the statement is assumed not to store pointers to positions
  // at which no such object fits, such as one past the end of an object. As
  // offsets make dereferencing costly, they are only added to candidates
  // that may point into objects that are larger than the target type.
  // To bound the size of the formula and of the value sets, this is done only
  // for pointers with at most max_pointer_candidates candidate values
  // (including their own previous value). Restricting a pointer to some of
  // its candidates would exclude values the statement may store, so the
  // other pointers are assigned arbitrary values.
  bool too_many_candidates = false;
  for(std::size_t i = 0; i < pointers.size(); ++i)
  {
    const exprt &pointer = pointers[i];
    const typet &type = pointer.type();
    std::vector<const exprt *> chosen{&candidates[i]};
    for(const auto &candidate : candidates)
    {
      if(
        &candidate == &candidates[i] ||
        !is_compatible_pointer(type, candidate.type()))
        continue;
      if(chosen.size() == max_pointer_candidates)
      {
        chosen.clear();
        break;
      }
      chosen.push_back(&candidate);
    }

    if(chosen.empty())
    {
      too_many_candidates = true;
      symex_assign(state, pointer, arbitrary_pointer(type));
      continue;
    }

    // The candidates that may point into an object in which more than one
    // object of the pointer's target type fits: the statement may store a
    // pointer to any position in that object (pointer arithmetic, interior
    // pointers).
    const mp_integer element_size = pointee_size(type, ns);
    std::vector<const exprt *> fixed, movable;
    for(const exprt *candidate : chosen)
    {
      const auto &candidate_extent = extent(candidate);
      if(!candidate_extent.has_value() || *candidate_extent > element_size)
        movable.push_back(candidate);
      else if(candidate != &candidates[i])
        fixed.push_back(candidate);
    }

    // a choice among: the previous value, the fixed candidates, a position
    // within the objects the movable candidates point into, and null
    exprt value = null_pointer_exprt{to_pointer_type(type)};
    for(auto it = fixed.rbegin(); it != fixed.rend(); ++it)
    {
      value = if_exprt{
        path_storage.build_symex_nondet(bool_typet{}, source_location),
        typecast_exprt::conditional_cast(**it, type),
        std::move(value)};
    }
    if(!movable.empty())
    {
      // the position must leave room for an object of the target type,
      // unless it is the one the candidate points to
      const symbol_exprt moved = new_temporary("moved_pointer", type);
      const exprt offset =
        path_storage.build_symex_nondet(signed_size_type(), source_location);
      symex_assign(state, moved, move_pointer(movable, offset, type));
      const exprt choice =
        path_storage.build_symex_nondet(bool_typet{}, source_location);
      value = if_exprt{choice, moved, std::move(value)};
      symex_assume(
        state,
        or_exprt{
          not_exprt{choice},
          equal_exprt{offset, from_integer(0, offset.type())},
          fits(moved, offset, element_size)});
    }
    value = if_exprt{
      path_storage.build_symex_nondet(bool_typet{}, source_location),
      typecast_exprt::conditional_cast(candidates[i], type),
      std::move(value)};
    symex_assign(state, pointer, value);
  }

  // Unknown targets are common (for example, the pointers stored in memory
  // that is allocated, but not yet written), and mean that the pointer may
  // hold any value, including addresses of objects that are not in the set.
  if(unknown_target)
  {
    log.debug() << "havocking the objects reachable at " << source_location
                << ": some pointers have unknown targets, objects only "
                   "reachable through them keep their values"
                << messaget::eom;
  }

  if(too_many_candidates)
  {
    log.warning() << "havocking the objects reachable at " << source_location
                  << ": some pointers have more than " << max_pointer_candidates
                  << " possible values, and are assigned arbitrary values"
                  << messaget::eom;
  }
}
