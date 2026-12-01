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
#include <functional>
#include <iterator>
#include <set>
#include <unordered_map>
#include <unordered_set>

/// The maximum number of candidate values of a pointer stored in a havocked
/// object.
static const std::size_t max_pointer_candidates = 64;

/// The maximum number of elements of an array whose pointer elements are
/// restricted to candidate values.
static const std::size_t max_array_elements = 64;

/// The maximum total number of candidate values of the pointers that one
/// statement restricts to candidate values; the other pointers are assigned
/// arbitrary values.
static const std::size_t max_pointer_choices = 1 << 16;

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

/// \return The address of the start of \p object, as a pointer to its
///   first element if it is an array (as value sets represent it).
static exprt start_address(const exprt &object)
{
  if(object.type().id() == ID_array)
    return address_of_exprt{
      index_exprt{object, from_integer(0, c_index_type())}};
  return address_of_exprt{object};
}

/// \return The alignment given in the source for \p type, or 0 if none is
///   given.
static mp_integer given_alignment(const typet &type)
{
  const auto alignment = numeric_cast<mp_integer>(
    static_cast<const exprt &>(type.find(ID_C_alignment)));
  return alignment.has_value() && *alignment > 0 ? *alignment : mp_integer{0};
}

/// \return A lower bound of the alignment of objects of type \p type, as
///   CBMC lays out objects: scalars are aligned to their size (if it is a
///   power of two), arrays to their elements, and structs and unions that
///   are not packed to their most strictly aligned member, unless the source
///   gives a smaller alignment. Larger alignments given in the source are
///   ignored, so that the bound also holds for objects of a type without
///   that alignment that the pointer points into.
static mp_integer alignment_of(const typet &type, const namespacet &ns)
{
  if(type.get_bool(ID_C_packed))
    return 1;
  mp_integer result = 1;
  if(type.id() == ID_array)
    result = alignment_of(to_array_type(type).element_type(), ns);
  else if(type.id() == ID_struct_tag || type.id() == ID_union_tag)
  {
    const struct_union_typet &struct_union_type =
      ns.follow_tag(to_struct_or_union_tag_type(type));
    if(struct_union_type.get_bool(ID_C_packed))
      return 1;
    for(const auto &component : struct_union_type.components())
    {
      if(component.type().id() != ID_c_bit_field && !component.get_is_padding())
        result = std::max(result, alignment_of(component.type(), ns));
    }
    const mp_integer given = given_alignment(struct_union_type);
    if(given > 0)
      result = std::min(result, given);
  }
  else if(type.id() == ID_c_enum_tag)
    result = alignment_of(ns.follow_tag(to_c_enum_tag_type(type)), ns);
  else if(type.id() == ID_c_enum)
    result = alignment_of(to_c_enum_type(type).underlying_type(), ns);
  else if(
    type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
    type.id() == ID_floatbv || type.id() == ID_fixedbv ||
    type.id() == ID_c_bool || type.id() == ID_pointer)
  {
    const auto size = pointer_offset_size(type, ns);
    if(size.has_value() && *size > bytest{0})
    {
      const mp_integer &s = size->get();
      // a power of two
      if(bitwise_and(s, s - 1) == 0)
        result = s;
    }
  }
  const mp_integer given = given_alignment(type);
  return given > 0 ? std::min(result, given) : result;
}

/// \return True iff CBMC lays out the members and elements of objects of
///   type \p type at positions that are multiples of their \ref alignment_of
///   relative to the start of the object: \p type contains no packed struct
///   or union, and no type with a given alignment that is smaller than the
///   alignment of its members or of its size. In other objects, objects of
///   any type may be at any position.
/// \param type: The type of an object
/// \param ns: Namespace
/// \param [in,out] cache: The result for the struct and union tags visited
static bool has_natural_layout(
  const typet &type,
  const namespacet &ns,
  std::unordered_map<irep_idt, bool> &cache)
{
  if(type.get_bool(ID_C_packed))
    return false;
  if(type.id() == ID_array)
  {
    const typet &element_type = to_array_type(type).element_type();
    return has_natural_layout(element_type, ns, cache) &&
           alignment_of(type, ns) == alignment_of(element_type, ns);
  }
  if(type.id() == ID_struct_tag || type.id() == ID_union_tag)
  {
    const irep_idt &identifier =
      to_struct_or_union_tag_type(type).get_identifier();
    const auto entry = cache.find(identifier);
    if(entry != cache.end())
      return entry->second;
    // a recursive type contains itself only through pointers
    cache[identifier] = true;
    const struct_union_typet &struct_union_type =
      ns.follow_tag(to_struct_or_union_tag_type(type));
    bool result = !struct_union_type.get_bool(ID_C_packed);
    mp_integer members = 1;
    for(const auto &component : struct_union_type.components())
    {
      if(!result)
        break;
      if(component.type().id() == ID_c_bit_field || component.get_is_padding())
        continue;
      result = has_natural_layout(component.type(), ns, cache);
      members = std::max(members, alignment_of(component.type(), ns));
    }
    const mp_integer given = given_alignment(struct_union_type);
    if(given > 0 && given < members)
      result = false;
    if(given_alignment(type) > 0 && given_alignment(type) < members)
      result = false;
    cache[identifier] = result;
    return result;
  }
  const mp_integer given = given_alignment(type);
  if(given > 0)
  {
    typet without_alignment = type;
    without_alignment.remove(ID_C_alignment);
    return given >= alignment_of(without_alignment, ns);
  }
  return true;
}

/// The objects that a pointer may point into, with their sizes.
struct pointer_targetst
{
  /// Whether all targets are known objects of known size.
  bool known = true;
  /// Whether all targets of unknown size, if their type is known, have a
  /// natural layout (see \ref has_natural_layout).
  bool natural_layout = true;
  std::vector<std::pair<exprt, mp_integer>> objects;
};

/// \return The objects (other than null) that a pointer with value set
///   \p targets may point into.
/// \param targets: A value set
/// \param ns: Namespace
/// \param [in,out] layouts: Cache for \ref has_natural_layout
static pointer_targetst targets_of(
  const std::vector<exprt> &targets,
  const namespacet &ns,
  std::unordered_map<irep_idt, bool> &layouts)
{
  pointer_targetst result;
  for(const auto &target : targets)
  {
    if(target.id() != ID_object_descriptor)
    {
      result.known = false;
      continue;
    }
    const exprt &root = to_object_descriptor_expr(target).root_object();
    if(root.id() == ID_null_object)
      continue;
    const auto size = root.id() == ID_integer_address
                        ? std::optional<bytest>{}
                        : pointer_offset_size(root.type(), ns);
    if(size.has_value())
      result.objects.emplace_back(root, size->get());
    else
    {
      result.known = false;
      if(
        root.id() != ID_integer_address &&
        !has_natural_layout(root.type(), ns, layouts))
      {
        result.natural_layout = false;
      }
    }
  }
  return result;
}

/// \return A pointer of type \p type to a position within one of the
///   \p objects (with their sizes) at which an object of \p element_size
///   bytes fits and that is a multiple of \p element_alignment, or to the
///   start of one of the objects. Positions are expressed relative to the
///   start of the objects, so that the solver only needs to consider the bits
///   that the sizes require.
/// \param objects: Objects with their sizes
/// \param element_size: Size of the objects that \p type points to
/// \param element_alignment: Alignment of the objects that \p type points to
/// \param type: A pointer type
/// \param new_choice: Returns a fresh nondeterministic Boolean
/// \param new_value: Returns a fresh nondeterministic value of a given type
static exprt move_within_objects(
  const std::vector<std::pair<exprt, mp_integer>> &objects,
  const mp_integer &element_size,
  const mp_integer &element_alignment,
  const typet &type,
  const std::function<exprt()> &new_choice,
  const std::function<exprt(const typet &)> &new_value)
{
  PRECONDITION(!objects.empty());
  const typet char_pointer = pointer_type(char_type());
  const typet offset_type = signed_size_type();

  exprt start = nil_exprt{}, size = nil_exprt{};
  mp_integer largest = 0;
  for(auto it = objects.rbegin(); it != objects.rend(); ++it)
  {
    const exprt object_start =
      typecast_exprt{start_address(it->first), char_pointer};
    const exprt object_size = from_integer(it->second, offset_type);
    largest = std::max(largest, it->second);
    if(start.is_nil())
    {
      start = object_start;
      size = object_size;
    }
    else
    {
      const exprt choice = new_choice();
      start = if_exprt{choice, object_start, std::move(start)};
      size = if_exprt{choice, object_size, std::move(size)};
    }
  }

  // positions that are multiples of the alignment, which needs few bits
  const std::size_t width =
    largest > element_size
      ? address_bits((largest - element_size) / element_alignment + 1)
      : 1;
  exprt position =
    typecast_exprt{new_value(unsignedbv_typet{width}), offset_type};
  if(element_alignment > 1)
    position =
      mult_exprt{position, from_integer(element_alignment, offset_type)};
  return if_exprt{
    binary_relation_exprt{
      position,
      ID_le,
      minus_exprt{size, from_integer(element_size, offset_type)}},
    typecast_exprt::conditional_cast(plus_exprt{start, position}, type),
    typecast_exprt::conditional_cast(start, type)};
}

/// \return A pointer of type \p type to a position within the object that
///   \p pointer (a symbol) points to at which an object of \p element_size
///   bytes fits and that is a multiple of \p element_alignment, or
///   \p pointer itself, using the object size of \p pointer.
/// \param pointer: A symbol of pointer type
/// \param element_size: Size of the objects that \p type points to
/// \param element_alignment: Alignment of the objects that \p type points to
/// \param type: A pointer type
/// \param value: A nondeterministic value of type `signed_size_type()`
static exprt move_within_object_of(
  const symbol_exprt &pointer,
  const mp_integer &element_size,
  const mp_integer &element_alignment,
  const typet &type,
  const exprt &value)
{
  const typet &offset_type = value.type();
  const exprt position =
    element_alignment > 1
      ? exprt{mult_exprt{value, from_integer(element_alignment, offset_type)}}
      : value;
  const exprt size =
    typecast_exprt{object_size_exprt{pointer, size_type()}, offset_type};
  const exprt fits = and_exprt{
    {not_exprt{equal_exprt{
       pointer_object(pointer),
       pointer_object(null_pointer_exprt{to_pointer_type(pointer.type())})}},
     binary_relation_exprt{position, ID_ge, from_integer(0, offset_type)},
     binary_relation_exprt{
       position,
       ID_le,
       minus_exprt{size, from_integer(element_size, offset_type)}}}};
  return if_exprt{
    fits,
    typecast_exprt::conditional_cast(
      plus_exprt{
        pointer,
        minus_exprt{position, pointer_offset_exprt{pointer, offset_type}}},
      type),
    typecast_exprt::conditional_cast(pointer, type)};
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
    candidates.push_back(start_address(object));

  // the parts that are not pointers
  for(const auto &other : others)
  {
    symex_assign(
      state, other, side_effect_expr_nondett{other.type(), source_location});
  }

  // whether the types of objects have a natural layout, by struct tag
  std::unordered_map<irep_idt, bool> layouts;

  // The objects each candidate may point into, computed on demand: the value
  // sets of the previous values may be large.
  std::vector<std::optional<pointer_targetst>> candidate_targets_cache(
    candidates.size());
  auto candidate_targets =
    [&](const exprt *candidate) -> const pointer_targetst &
  {
    const std::size_t i = candidate - candidates.data();
    auto &entry = candidate_targets_cache[i];
    if(!entry.has_value())
    {
      if(i < pointers.size())
      {
        entry = targets_of(
          state.value_set.get_value_set(
            state.rename<L1>(candidates[i], ns).get(), ns),
          ns,
          layouts);
      }
      else
      {
        const exprt &object = objects[i - pointers.size()];
        entry = pointer_targetst{};
        const auto size = pointer_offset_size(object.type(), ns);
        if(size.has_value())
          entry->objects.emplace_back(object, size->get());
        else
        {
          entry->known = false;
          entry->natural_layout =
            has_natural_layout(object.type(), ns, layouts);
        }
      }
    }
    return *entry;
  };

  auto new_choice = [this, &source_location]()
  { return path_storage.build_symex_nondet(bool_typet{}, source_location); };
  auto new_value = [this, &source_location](const typet &type)
  { return path_storage.build_symex_nondet(type, source_location); };

  // A pointer of type type to a position within the objects that the
  // candidates in movable point into, at which an object of element_size
  // bytes fits, or the start of one of these objects. In objects with a
  // natural layout, the position is a multiple of element_alignment
  // relative to the start of the object; in others, it is arbitrary.
  auto move_pointer = [&](
                        const std::vector<const exprt *> &movable,
                        const typet &type,
                        const mp_integer &element_size,
                        const mp_integer &element_alignment)
  {
    // the objects with a natural layout, and the others
    std::vector<std::pair<exprt, mp_integer>> aligned, unaligned;
    std::set<exprt> seen;
    std::vector<const exprt *> unknown;
    bool unknown_aligned = true;
    for(const exprt *candidate : movable)
    {
      const pointer_targetst &targets = candidate_targets(candidate);
      if(!targets.known)
      {
        unknown.push_back(candidate);
        unknown_aligned = unknown_aligned && targets.natural_layout;
      }
      for(const auto &object : targets.objects)
      {
        if(!seen.insert(object.first).second)
          continue;
        if(has_natural_layout(object.first.type(), ns, layouts))
          aligned.push_back(object);
        else
          unaligned.push_back(object);
      }
    }

    std::optional<exprt> result;
    for(const auto &group :
        {std::make_pair(&aligned, element_alignment),
         std::make_pair(&unaligned, mp_integer{1})})
    {
      if(group.first->empty())
        continue;
      const exprt moved = move_within_objects(
        *group.first, element_size, group.second, type, new_choice, new_value);
      result =
        result.has_value() ? if_exprt{new_choice(), moved, *result} : moved;
    }

    // candidates with unknown targets: move them within whatever object
    // they point to
    if(!unknown.empty())
    {
      const typet char_pointer = pointer_type(char_type());
      exprt base =
        typecast_exprt::conditional_cast(*unknown.back(), char_pointer);
      for(auto it = std::next(unknown.rbegin()); it != unknown.rend(); ++it)
      {
        base = if_exprt{
          new_choice(),
          typecast_exprt::conditional_cast(**it, char_pointer),
          std::move(base)};
      }
      // a temporary keeps the simplifier from distributing the following
      // over the choice among the candidates
      const symbol_exprt pointer =
        new_temporary("movable_pointer", char_pointer);
      symex_assign(state, pointer, base);
      const exprt moved = move_within_object_of(
        pointer,
        element_size,
        unknown_aligned ? element_alignment : mp_integer{1},
        type,
        new_value(signed_size_type()));
      result =
        result.has_value() ? if_exprt{new_choice(), moved, *result} : moved;
    }

    return *result;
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
  // the value sets, and hence dereferencing, precise. A pointer moved within
  // an object points to the start of the object plus a nondeterministic
  // position that leaves room for an object of the pointer's target type:
  // the statement is assumed not to store pointers to positions at which no
  // such object fits, such as one past the end of an object. In objects with
  // a natural layout, the position is a multiple of the alignment of the
  // target type: the statement is assumed not to store misaligned pointers
  // (positions at arbitrary bytes make dereferencing an array of int after
  // the statement 25 times slower). As positions make dereferencing costly,
  // they are only added to candidates that may point into objects that are
  // larger than the target type.
  // To bound the size of the formula and of the value sets, this is done only
  // for pointers with at most max_pointer_candidates candidate values
  // (including their own previous value). Restricting a pointer to some of
  // its candidates would exclude values the statement may store, so the
  // other pointers are assigned arbitrary values. To bound the size of the
  // formula for statements that change many pointers, pointers are also
  // assigned arbitrary values once the pointers restricted to candidates
  // have max_pointer_choices candidates in total.

  // the indices of the candidates by the type they point to, and of the
  // candidates that are compatible with all pointers (see
  // is_compatible_pointer)
  std::unordered_map<typet, std::vector<std::size_t>, irep_hash>
    candidates_by_type;
  std::vector<std::size_t> generic_candidates;
  for(std::size_t j = 0; j < candidates.size(); ++j)
  {
    if(is_generic_pointer(candidates[j].type()))
      generic_candidates.push_back(j);
    else
    {
      candidates_by_type[to_pointer_type(candidates[j].type()).base_type()]
        .push_back(j);
    }
  }

  bool too_many_candidates = false, too_many_choices = false;
  std::size_t pointer_choices = 0;
  for(std::size_t i = 0; i < pointers.size(); ++i)
  {
    const exprt &pointer = pointers[i];
    const typet &type = pointer.type();

    // the compatible candidates (including the pointer's own previous
    // value), in the order of their indices; none if there are too many
    std::vector<std::size_t> compatible;
    if(is_generic_pointer(type))
    {
      if(candidates.size() <= max_pointer_candidates)
      {
        for(std::size_t j = 0; j < candidates.size(); ++j)
          compatible.push_back(j);
      }
    }
    else
    {
      const auto by_type =
        candidates_by_type.find(to_pointer_type(type).base_type());
      const std::vector<std::size_t> empty;
      const std::vector<std::size_t> &same_type =
        by_type == candidates_by_type.end() ? empty : by_type->second;
      if(same_type.size() + generic_candidates.size() <= max_pointer_candidates)
      {
        std::merge(
          same_type.begin(),
          same_type.end(),
          generic_candidates.begin(),
          generic_candidates.end(),
          std::back_inserter(compatible));
      }
    }

    // its own previous value first
    std::vector<const exprt *> chosen;
    if(!compatible.empty())
    {
      chosen.push_back(&candidates[i]);
      for(const std::size_t j : compatible)
      {
        if(j != i)
          chosen.push_back(&candidates[j]);
      }
    }

    if(chosen.empty())
    {
      too_many_candidates = true;
      symex_assign(state, pointer, arbitrary_pointer(type));
      continue;
    }

    if(pointer_choices + chosen.size() > max_pointer_choices)
    {
      too_many_choices = true;
      symex_assign(state, pointer, arbitrary_pointer(type));
      continue;
    }
    pointer_choices += chosen.size();

    // The candidates that may point into an object in which more than one
    // object of the pointer's target type fits: the statement may store a
    // pointer to any position in that object (pointer arithmetic, interior
    // pointers).
    const mp_integer element_size = pointee_size(type, ns);
    const mp_integer element_alignment =
      alignment_of(to_pointer_type(type).base_type(), ns);
    std::vector<const exprt *> fixed, movable;
    for(const exprt *candidate : chosen)
    {
      const pointer_targetst &targets = candidate_targets(candidate);
      if(
        !targets.known ||
        std::any_of(
          targets.objects.begin(),
          targets.objects.end(),
          [&element_size](const std::pair<exprt, mp_integer> &object)
          { return object.second > element_size; }))
      {
        movable.push_back(candidate);
      }
      if(candidate != &candidates[i])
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
      value = if_exprt{
        path_storage.build_symex_nondet(bool_typet{}, source_location),
        move_pointer(movable, type, element_size, element_alignment),
        std::move(value)};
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

  if(too_many_choices)
  {
    log.warning() << "havocking the objects reachable at " << source_location
                  << ": the pointers have more than " << max_pointer_choices
                  << " possible values in total, and some are assigned "
                     "arbitrary values"
                  << messaget::eom;
  }
}
