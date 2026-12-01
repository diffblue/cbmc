/*******************************************************************\

Module: C++ Language Type Checking

Author: Kiro

\*******************************************************************/

/// \file
/// Base class subobjects of a flattened class layout

#include <util/c_types.h>
#include <util/config.h>
#include <util/pointer_offset_size.h>

#include "cpp_typecheck.h"

#include <map>
#include <optional>
#include <unordered_map>

/// Whether \p component occupies storage in the flattened layout (the layout
/// ignores member functions, static members and member types, and an empty
/// potentially-overlapping member has zero size and is not in the sequence:
/// make_empty_potentially_overlapping_members_zero_sized).
static bool is_storage(const struct_typet::componentt &component)
{
  return component.type().id() != ID_code &&
         !component.get_bool(ID_is_static) && !component.get_bool(ID_is_type) &&
         component.find("#nua_type").is_nil();
}

/// The offsets of the components of \p type, as member_offset computes them
/// one at a time: a component whose offset member_offset does not know (it
/// follows an unpadded bit-field run or a member of unknown size) is absent.
/// One pass instead of one member_offset call per component, which made
/// base_subobjects quadratic in the number of components (about a tenth of
/// the type-checking time of CBMC's own jbmc_parse_options.cpp).
static std::unordered_map<irep_idt, bytest>
component_offsets(const struct_typet &type, const namespacet &ns)
{
  std::unordered_map<irep_idt, bytest> result;
  bytest offset{0};
  std::size_t bit_field_bits = 0;
  for(const auto &comp : type.components())
  {
    result.emplace(comp.get_name(), offset);
    if(
      comp.get_bool(ID_is_type) || comp.get_bool(ID_is_static) ||
      comp.type().id() == ID_code)
    {
      continue;
    }
    if(comp.type().id() == ID_c_bit_field || comp.is_boolean())
    {
      bit_field_bits += comp.type().id() == ID_c_bit_field
                          ? to_c_bit_field_type(comp.type()).get_width()
                          : 1;
      offset +=
        bits_to_bytes_trunc(bitst{bit_field_bits}, config.ansi_c.char_width);
      bit_field_bits %= config.ansi_c.char_width;
    }
    else
    {
      if(bit_field_bits != 0)
        break;
      const auto size = pointer_offset_size(comp.type(), ns);
      if(!size.has_value())
        break;
      offset += *size;
    }
  }
  return result;
}

std::vector<cpp_typecheckt::base_subobjectt> cpp_typecheckt::base_subobjects(
  const struct_typet &derived,
  const irep_idt &base)
{
  // N5008 [class.mi]/4: each distinct occurrence of a non-virtual base class
  // in the class lattice of the most derived class is a distinct subobject,
  // each virtual base class a single one.  add_base_components records on
  // every flattened component the path of base classes through which it is
  // reached (#subobject_path, starting at a direct base of `derived' or at
  // the virtual base that contains it); a subobject of `base' is a path
  // prefix ending in `base', and it starts at its first storage component.
  std::vector<base_subobjectt> result;
  if(derived.get(ID_name) == base)
  {
    result.push_back({{}, bytest{0}, irep_idt{}});
    return result;
  }
  const namespacet ns{symbol_table};
  std::map<std::vector<irep_idt>, std::size_t> index_of;
  std::optional<std::unordered_map<irep_idt, bytest>> offsets;
  for(const auto &component : derived.components())
  {
    const auto &steps = component.find(ID_C_subobject_path).get_sub();
    if(steps.empty() || !is_storage(component) || component.get_is_padding())
      continue;
    std::vector<irep_idt> prefix;
    for(const auto &step : steps)
    {
      prefix.push_back(step.id());
      if(step.id() != base)
        continue;
      if(!offsets.has_value())
        offsets = component_offsets(derived, ns);
      const auto offset_it = offsets->find(component.get_name());
      if(offset_it == offsets->end())
        continue;
      const bytest offset = offset_it->second;
      const auto it = index_of.find(prefix);
      if(it == index_of.end())
      {
        index_of.emplace(prefix, result.size());
        result.push_back({prefix, offset, component.get(ID_C_virtual_base)});
      }
      else if(offset < result[it->second].offset)
        result[it->second].offset = offset;
    }
  }
  return result;
}
