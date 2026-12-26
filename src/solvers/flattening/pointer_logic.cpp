/*******************************************************************\

Module: Pointer Logic

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Pointer Logic

#include "pointer_logic.h"

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/invariant.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/pointer_predicates.h>
#include <util/prefix.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

bool pointer_logict::is_dynamic_object(const exprt &expr) const
{
  return expr.type().get_bool(ID_C_dynamic) ||
         (expr.id() == ID_symbol &&
          has_prefix(
            id2string(to_symbol_expr(expr).identifier()),
            SYMEX_DYNAMIC_PREFIX "::"));
}

void pointer_logict::get_dynamic_objects(std::vector<mp_integer> &o) const
{
  o.clear();
  mp_integer nr = 0;

  for(auto it = objects.cbegin(); it != objects.cend(); ++it, ++nr)
    if(is_dynamic_object(*it))
      o.push_back(nr);
}

mp_integer pointer_logict::add_object(const exprt &expr)
{
  // remove any index/member

  if(expr.id()==ID_index)
  {
    return add_object(to_index_expr(expr).array());
  }
  else if(expr.id()==ID_member)
  {
    return add_object(to_member_expr(expr).compound());
  }

  return objects.number(expr);
}

exprt pointer_logict::pointer_expr(
  const mp_integer &object,
  const pointer_typet &type) const
{
  return pointer_expr({object, bytest{0}}, type);
}

/// The address of the part of \p object_expr at \p offset, as a pointer of
/// \p type.
static exprt object_pointer_expr(
  const exprt &object_expr,
  const bytest &offset,
  const pointer_typet &type,
  const namespacet &ns)
{
  typet subtype = type.base_type();
  // In a counterexample we may end up with void pointers with an offset;
  // handle this just like GCC does and treat them as char pointers:
  // https://gcc.gnu.org/onlinedocs/gcc-4.8.0/gcc/Pointer-Arith.html
  if(subtype.id() == ID_empty)
    subtype = char_type();
  if(object_expr.id() == ID_string_constant)
  {
    subtype = object_expr.type();

    // a string constant must be array-typed with fixed size
    const array_typet &array_type = to_array_type(object_expr.type());
    // each array element is one byte
    const bytest array_size =
      numeric_cast_v<bytest>(to_constant_expr(array_type.size()));
    if(array_size > offset)
    {
      to_array_type(subtype).size() =
        from_integer(array_size - offset, array_type.size().type());
    }
  }
  auto deep_object_opt =
    get_subexpression_at_offset(object_expr, offset, subtype, ns);
  if(!deep_object_opt.has_value())
  {
    // There is no part of the object of the pointee type at this offset, for
    // example because the pointee type has no size. Show the byte address.
    const address_of_exprt object_address{object_expr};
    if(offset == bytest{0})
      return typecast_exprt::conditional_cast(object_address, type);
    return typecast_exprt::conditional_cast(
      plus_exprt(
        typecast_exprt(object_address, pointer_type(char_type())),
        from_integer(offset, pointer_diff_type())),
      type);
  }
  exprt deep_object = deep_object_opt.value();
  simplify(deep_object, ns);
  if(
    deep_object.id() != ID_byte_extract_little_endian &&
    deep_object.id() != ID_byte_extract_big_endian)
  {
    return typecast_exprt::conditional_cast(
      address_of_exprt(deep_object), type);
  }

  const byte_extract_exprt &be = to_byte_extract_expr(deep_object);
  const address_of_exprt base(be.op());
  if(be.offset() == 0)
    return typecast_exprt::conditional_cast(base, type);

  // be.op() may be a part of the object, such as an array element, so the
  // offset into be.op() may differ from the offset into the object
  const bytest part_offset =
    numeric_cast_v<bytest>(to_constant_expr(be.offset()));
  const auto object_size = pointer_offset_size(be.op().type(), ns);
  if(object_size.has_value() && *object_size <= bytest{1})
  {
    return typecast_exprt::conditional_cast(
      plus_exprt(base, from_integer(part_offset, pointer_diff_type())), type);
  }
  else if(object_size.has_value() && part_offset % *object_size == bytest{0})
  {
    return typecast_exprt::conditional_cast(
      plus_exprt(
        base, from_integer(part_offset / *object_size, pointer_diff_type())),
      type);
  }
  else
  {
    return typecast_exprt::conditional_cast(
      plus_exprt(
        typecast_exprt(base, pointer_type(char_type())),
        from_integer(part_offset, pointer_diff_type())),
      type);
  }
}

exprt pointer_expr_for_object(
  const mp_integer &object,
  const bytest &offset,
  const pointer_typet &type,
  const std::function<const exprt *(const mp_integer &)> &object_expr,
  const namespacet &ns)
{
  if(object == 0) // NULL?
  {
    if(offset == bytest{0})
    {
      return null_pointer_exprt(type);
    }
    else
    {
      null_pointer_exprt null(type);
      return plus_exprt(null, from_integer(offset, pointer_diff_type()));
    }
  }
  else if(object == 1) // INVALID?
  {
    return constant_exprt("INVALID", type);
  }

  const exprt *const expr = object_expr(object);
  if(expr == nullptr)
    return constant_exprt("INVALID-" + integer2string(object), type);

  return object_pointer_expr(*expr, offset, type, ns);
}

exprt pointer_logict::pointer_expr(
  const pointert &pointer,
  const pointer_typet &type) const
{
  return pointer_expr_for_object(
    pointer.object,
    pointer.offset,
    type,
    [this](const mp_integer &object) -> const exprt *
    {
      if(object >= objects.size())
        return nullptr;
      return &objects[numeric_cast_v<std::size_t>(object)];
    },
    ns);
}

pointer_logict::pointer_logict(const namespacet &_ns):ns(_ns)
{
  // add NULL
  null_object=objects.number(exprt(ID_NULL));
  CHECK_RETURN(null_object == 0);

  // add INVALID
  invalid_object=objects.number(exprt("INVALID"));
  // pointer_expr_for_object relies on this numbering
  CHECK_RETURN(invalid_object == 1);
}

pointer_logict::~pointer_logict()
{
}
