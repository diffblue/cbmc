/*******************************************************************\

Module: Linking: layout compatibility of types

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Compatibility of the types that a declaration and a definition of the same
/// function or object use, and conversions between such types.

#include "layout_compatibility.h"

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/expr_initializer.h>
#include <util/expr_util.h>
#include <util/namespace.h>
#include <util/pointer_offset_size.h>
#include <util/std_expr.h>

#include <algorithm>
#include <map>
#include <utility>
#include <vector>

namespace
{
/// The classes of types that the compatibility relation distinguishes.
enum class classt
{
  ZERO,
  POINTER,
  INTEGER,
  FLOAT,
  STRUCT,
  UNION,
  ARRAY,
  OTHER
};

/// How a type is converted to another one, see match().
enum class patht
{
  /// The types are equal.
  EQUAL,
  /// Both types are zero-sized.
  ZERO,
  /// A typecast between scalars of the same width.
  SCALAR,
  /// Member by member, between two structs.
  STRUCTWISE,
  /// The sole member of the source.
  UNWRAP_FROM,
  /// The target's sole member, built from the source.
  WRAP_TO,
  /// Reinterpretation of the source's bytes.
  BYTES
};

struct matcht
{
  layout_compatibilityt result;
  patht path;
};

const matcht incompatible{layout_compatibilityt::INCOMPATIBLE, patht::BYTES};

/// A member of a struct or union that is neither zero-sized nor padding.
struct membert
{
  irep_idt name;
  typet type;
  mp_integer offset;
};

const typet &element_type(const typet &type)
{
  if(type.id() == ID_vector)
    return to_vector_type(type).element_type();
  return to_array_type(type).element_type();
}

const typet &follow_tags(const typet &type, const namespacet &ns)
{
  if(type.id() == ID_struct_tag)
    return ns.follow_tag(to_struct_tag_type(type));
  else if(type.id() == ID_union_tag)
    return ns.follow_tag(to_union_tag_type(type));
  else if(type.id() == ID_c_enum_tag)
    return ns.follow_tag(to_c_enum_tag_type(type));
  else
    return type;
}

std::optional<mp_integer> size_in_bits(const typet &type, const namespacet &ns)
{
  if(type.id() == ID_empty)
    return mp_integer{0};
  auto bits = pointer_offset_bits(type, ns);
  if(!bits.has_value())
    return {};
  return bits->get();
}

bool is_incomplete(const typet &type)
{
  return (type.id() == ID_struct || type.id() == ID_union) &&
         to_struct_union_type(type).is_incomplete();
}

bool is_zero_sized(const typet &type, const namespacet &ns)
{
  if(is_incomplete(type))
    return false;
  if(type.id() == ID_empty || is_zero_width(type, ns))
    return true;
  auto size = size_in_bits(type, ns);
  return size.has_value() && *size == 0;
}

/// \param type: a type with tags already followed
classt classify(const typet &type, const namespacet &ns)
{
  if(is_zero_sized(type, ns))
    return classt::ZERO;

  const irep_idt &id = type.id();
  if(id == ID_pointer)
    return classt::POINTER;
  else if(
    id == ID_signedbv || id == ID_unsignedbv || id == ID_bv ||
    id == ID_c_bool || id == ID_bool || id == ID_c_enum ||
    id == ID_c_bit_field || id == ID_fixedbv)
  {
    return classt::INTEGER;
  }
  else if(id == ID_floatbv)
    return classt::FLOAT;
  else if(id == ID_struct)
    return classt::STRUCT;
  else if(id == ID_union)
    return classt::UNION;
  else if(id == ID_array || id == ID_vector)
    return classt::ARRAY;
  else
    return classt::OTHER;
}

/// How an integer-like type reads its bits: "signed", "unsigned", "bool",
/// "fixedbv" or "bv" (for types without arithmetic interpretation).
/// \param type: a type with tags already followed
irep_idt integer_kind(const typet &type, const namespacet &ns)
{
  const irep_idt &id = type.id();
  if(id == ID_signedbv)
    return ID_signed;
  else if(id == ID_fixedbv)
    return ID_fixedbv;
  else if(id == ID_unsignedbv)
    return ID_unsigned;
  else if(id == ID_c_bool || id == ID_bool)
    return ID_bool;
  else if(id == ID_c_enum)
    return integer_kind(to_c_enum_type(type).underlying_type(), ns);
  else if(id == ID_c_bit_field)
  {
    return integer_kind(
      follow_tags(to_c_bit_field_type(type).underlying_type(), ns), ns);
  }
  else
    return ID_bv;
}

/// The members of \p type that are neither zero-sized nor padding, with their
/// offsets in bits, or an empty optional if an offset is unknown.
/// \param type: a struct or union type
std::optional<std::vector<membert>>
remaining_members(const struct_union_typet &type, const namespacet &ns)
{
  std::vector<membert> result;
  for(const auto &component : type.components())
  {
    if(component.get_is_padding() || is_zero_sized(component.type(), ns))
      continue;

    mp_integer offset = 0;
    if(type.id() == ID_struct)
    {
      auto bits =
        member_offset_bits(to_struct_type(type), component.get_name(), ns);
      if(!bits.has_value())
        return {};
      offset = bits->get();
    }

    result.push_back({component.get_name(), component.type(), offset});
  }
  return result;
}

/// The only remaining member of a struct or union, if it is at offset 0 and
/// as large as the whole object.
/// \param type: a type with tags already followed
std::optional<membert> covering_member(const typet &type, const namespacet &ns)
{
  if(type.id() != ID_struct && type.id() != ID_union)
    return {};

  auto members = remaining_members(to_struct_union_type(type), ns);
  if(
    !members.has_value() || members->size() != 1 ||
    members->front().offset != 0)
    return {};

  auto whole = size_in_bits(type, ns);
  auto part = size_in_bits(members->front().type, ns);
  if(!whole.has_value() || !part.has_value() || *whole != *part)
    return {};

  return members->front();
}

layout_compatibilityt worst(layout_compatibilityt a, layout_compatibilityt b)
{
  return std::max(a, b);
}

/// Choose the better of two matches; the earlier one wins a tie.
matcht better(const matcht &a, const matcht &b)
{
  return b.result < a.result ? b : a;
}

/// Matches types and converts values, remembering the matches of pairs of
/// types: types that wrap others on both sides would otherwise be matched an
/// exponential number of times.
class layout_matchert
{
public:
  explicit layout_matchert(const namespacet &ns) : ns(ns)
  {
  }

  matcht match(const typet &from, const typet &to)
  {
    const auto key = std::make_pair(from, to);
    const auto entry = cache.find(key);
    if(entry != cache.end())
      return entry->second;
    const matcht result = match_uncached(from, to);
    cache.emplace(key, result);
    return result;
  }

  exprt convert(const exprt &src, const typet &type);

private:
  const namespacet &ns;
  std::map<std::pair<typet, typet>, matcht> cache;

  matcht match_uncached(const typet &from, const typet &to);
  matcht match_same_size(
    const typet &from,
    const typet &to,
    const typet &from_followed,
    const typet &to_followed);
  matcht match_structwise(const struct_typet &from, const struct_typet &to);

  template <typename F>
  exprt build_struct(const typet &type, const exprt *source, F member_value);
};

/// Match two structs member by member.
matcht layout_matchert::match_structwise(
  const struct_typet &from,
  const struct_typet &to)
{
  auto from_members = remaining_members(from, ns);
  auto to_members = remaining_members(to, ns);
  if(
    !from_members.has_value() || !to_members.has_value() ||
    from_members->size() != to_members->size())
  {
    return incompatible;
  }

  layout_compatibilityt result = layout_compatibilityt::REPRESENTATION;
  for(std::size_t i = 0; i < from_members->size(); ++i)
  {
    const membert &f = (*from_members)[i];
    const membert &t = (*to_members)[i];
    if(f.offset != t.offset)
      return incompatible;
    const matcht m = match(f.type, t.type);
    if(m.result == layout_compatibilityt::INCOMPATIBLE)
      return incompatible;
    result = worst(result, m.result);
  }

  return {result, patht::STRUCTWISE};
}

/// \p from and \p to are not equal, not zero-sized, and of the same size.
matcht layout_matchert::match_same_size(
  const typet &from,
  const typet &to,
  const typet &from_followed,
  const typet &to_followed)
{
  const classt from_class = classify(from_followed, ns);
  const classt to_class = classify(to_followed, ns);

  if(from_class == classt::POINTER && to_class == classt::POINTER)
    return {layout_compatibilityt::REPRESENTATION, patht::SCALAR};

  if(from_class == classt::INTEGER && to_class == classt::INTEGER)
  {
    const irep_idt from_kind = integer_kind(from_followed, ns);
    const irep_idt to_kind = integer_kind(to_followed, ns);
    const bool same_meaning = from_kind == to_kind ||
                              (from_kind == ID_bv && to_kind != ID_bool) ||
                              (to_kind == ID_bv && from_kind != ID_bool);
    const layout_compatibilityt result =
      same_meaning ? layout_compatibilityt::REPRESENTATION
                   : layout_compatibilityt::REINTERPRET;
    // a typecast to or from a Boolean or a fixed-point number changes the
    // bits
    const bool typecast_keeps_bits =
      same_meaning || (from_kind != ID_bool && to_kind != ID_bool &&
                       from_kind != ID_fixedbv && to_kind != ID_fixedbv);
    return {result, typecast_keeps_bits ? patht::SCALAR : patht::BYTES};
  }

  if(
    (from_class == classt::POINTER && to_class == classt::INTEGER) ||
    (from_class == classt::INTEGER && to_class == classt::POINTER))
  {
    // reinterpret the bytes, as symex does for arguments of another type
    return {layout_compatibilityt::REINTERPRET, patht::BYTES};
  }

  if(from_class == classt::FLOAT && to_class == classt::FLOAT)
  {
    if(from_followed == to_followed)
      return {layout_compatibilityt::REPRESENTATION, patht::SCALAR};
    return {layout_compatibilityt::REINTERPRET, patht::BYTES};
  }

  // a float and an integer or pointer of the same size, and types such as
  // complex numbers: the bits are reinterpreted, as linking has always
  // permitted
  const auto is_scalar = [](classt c) {
    return c == classt::POINTER || c == classt::INTEGER || c == classt::FLOAT;
  };
  if(
    from_class == classt::OTHER || to_class == classt::OTHER ||
    (is_scalar(from_class) && is_scalar(to_class)))
  {
    return {layout_compatibilityt::REINTERPRET, patht::BYTES};
  }

  matcht best = incompatible;

  if(from_class == classt::STRUCT && to_class == classt::STRUCT)
  {
    best = match_structwise(
      to_struct_type(from_followed), to_struct_type(to_followed));
  }
  else if(from_class == classt::UNION && to_class == classt::UNION)
  {
    auto from_members = remaining_members(to_union_type(from_followed), ns);
    auto to_members = remaining_members(to_union_type(to_followed), ns);
    if(
      from_members.has_value() && to_members.has_value() &&
      from_members->size() == to_members->size())
    {
      layout_compatibilityt result = layout_compatibilityt::REPRESENTATION;
      for(std::size_t i = 0; i < from_members->size(); ++i)
      {
        result = worst(
          result, match((*from_members)[i].type, (*to_members)[i].type).result);
      }
      // the bytes of a union are converted as they are
      if(result != layout_compatibilityt::INCOMPATIBLE)
        best = {result, patht::BYTES};
    }
  }
  else if(from_class == classt::ARRAY && to_class == classt::ARRAY)
  {
    const matcht element =
      match(element_type(from_followed), element_type(to_followed));
    if(element.result != layout_compatibilityt::INCOMPATIBLE)
    {
      best = {
        worst(layout_compatibilityt::REPRESENTATION, element.result),
        patht::BYTES};
    }
  }

  if(best.result <= layout_compatibilityt::REPRESENTATION)
    return best;

  if(auto member = covering_member(from_followed, ns))
  {
    const matcht m = match(member->type, to);
    if(m.result != layout_compatibilityt::INCOMPATIBLE)
    {
      best = better(
        best,
        {worst(layout_compatibilityt::REPRESENTATION, m.result),
         patht::UNWRAP_FROM});
    }
  }

  if(best.result <= layout_compatibilityt::REPRESENTATION)
    return best;

  if(auto member = covering_member(to_followed, ns))
  {
    const matcht m = match(from, member->type);
    if(m.result != layout_compatibilityt::INCOMPATIBLE)
    {
      best = better(
        best,
        {worst(layout_compatibilityt::REPRESENTATION, m.result),
         patht::WRAP_TO});
    }
  }

  if(best.result <= layout_compatibilityt::REINTERPRET)
    return best;

  // no structural correspondence, but the same size: reinterpret the bytes
  return {layout_compatibilityt::REINTERPRET, patht::BYTES};
}

matcht layout_matchert::match_uncached(const typet &from, const typet &to)
{
  if(from == to)
    return {layout_compatibilityt::IDENTICAL, patht::EQUAL};

  const typet &from_followed = follow_tags(from, ns);
  const typet &to_followed = follow_tags(to, ns);

  // the size of an incomplete type is unknown
  if(is_incomplete(from_followed) || is_incomplete(to_followed))
    return incompatible;

  const bool from_zero = is_zero_sized(from_followed, ns);
  const bool to_zero = is_zero_sized(to_followed, ns);
  if(from_zero || to_zero)
  {
    if(from_zero && to_zero)
      return {layout_compatibilityt::REPRESENTATION, patht::ZERO};
    return incompatible;
  }

  const auto from_size = size_in_bits(from_followed, ns);
  const auto to_size = size_in_bits(to_followed, ns);
  if(!from_size.has_value() || !to_size.has_value() || *from_size != *to_size)
    return incompatible;

  if(from_followed == to_followed)
  {
    // different tags of the same definition
    if(from_followed.id() == ID_struct)
      return {layout_compatibilityt::REPRESENTATION, patht::STRUCTWISE};
    else if(from_followed.id() == ID_union)
      return {layout_compatibilityt::REPRESENTATION, patht::BYTES};
    else
      return {layout_compatibilityt::REPRESENTATION, patht::SCALAR};
  }

  return match_same_size(from, to, from_followed, to_followed);
}

/// Build a value of struct type \p type, whose remaining members are given by
/// \p member_value. Zero-sized members are zero. Padding members get the
/// bytes of \p source at the same offset, if \p source is given, and zero
/// otherwise.
template <typename F>
exprt layout_matchert::build_struct(
  const typet &type,
  const exprt *source,
  F member_value)
{
  const struct_typet &struct_type = to_struct_type(follow_tags(type, ns));
  exprt::operandst operands;
  operands.reserve(struct_type.components().size());
  std::size_t index = 0;
  for(const auto &component : struct_type.components())
  {
    if(component.get_is_padding() || is_zero_sized(component.type(), ns))
    {
      // only whole bytes of padding are copied: padding next to a bit-field
      // may start or end within a byte
      const auto offset =
        member_offset_bits(struct_type, component.get_name(), ns);
      const auto width = size_in_bits(component.type(), ns);
      if(
        source != nullptr && component.get_is_padding() && offset.has_value() &&
        offset->get() % 8 == 0 && width.has_value() && *width > 0 &&
        *width % 8 == 0)
      {
        operands.push_back(make_byte_extract(
          *source,
          from_integer(offset->get() / 8, c_index_type()),
          component.type()));
      }
      else
      {
        auto zero = zero_initializer(component.type(), source_locationt{}, ns);
        CHECK_RETURN(zero.has_value());
        operands.push_back(std::move(*zero));
      }
    }
    else
      operands.push_back(member_value(index++, component));
  }
  return struct_exprt{std::move(operands), type};
}

exprt layout_matchert::convert(const exprt &src, const typet &type)
{
  const matcht m = match(src.type(), type);
  PRECONDITION(m.result != layout_compatibilityt::INCOMPATIBLE);

  // conversions that would evaluate the source more than once, or not at
  // all, must not do so for a source that has side effects
  const bool has_side_effects = has_subexpr(src, ID_side_effect);

  switch(m.path)
  {
  case patht::EQUAL:
    return src;

  case patht::ZERO:
  {
    auto zero = zero_initializer(type, src.source_location(), ns);
    CHECK_RETURN(zero.has_value());
    if(has_side_effects)
      return binary_exprt{src, ID_comma, std::move(*zero), type};
    return *zero;
  }

  case patht::SCALAR:
    return typecast_exprt{src, type};

  case patht::STRUCTWISE:
  {
    if(has_side_effects)
      return make_byte_extract(src, from_integer(0, c_index_type()), type);
    auto from_members =
      remaining_members(to_struct_type(follow_tags(src.type(), ns)), ns);
    CHECK_RETURN(from_members.has_value());
    return build_struct(
      type,
      &src,
      [&](std::size_t index, const struct_typet::componentt &component)
      {
        const membert &from_member = (*from_members)[index];
        return convert(
          member_exprt{src, from_member.name, from_member.type},
          component.type());
      });
  }

  case patht::UNWRAP_FROM:
  {
    auto member = covering_member(follow_tags(src.type(), ns), ns);
    CHECK_RETURN(member.has_value());
    return convert(member_exprt{src, member->name, member->type}, type);
  }

  case patht::WRAP_TO:
  {
    const typet &followed = follow_tags(type, ns);
    auto member = covering_member(followed, ns);
    CHECK_RETURN(member.has_value());
    if(followed.id() == ID_union)
      return union_exprt{member->name, convert(src, member->type), type};
    // src is used once: the padding of the result is zero
    return build_struct(
      type,
      nullptr,
      [&](std::size_t, const struct_typet::componentt &component)
      { return convert(src, component.type()); });
  }

  case patht::BYTES:
    return make_byte_extract(src, from_integer(0, c_index_type()), type);
  }

  UNREACHABLE;
}
} // namespace

layout_compatibilityt
layout_compatibility(const typet &from, const typet &to, const namespacet &ns)
{
  return layout_matchert{ns}.match(from, to).result;
}

exprt layout_convert(const exprt &src, const typet &type, const namespacet &ns)
{
  return layout_matchert{ns}.convert(src, type);
}
