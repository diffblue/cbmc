/*******************************************************************\

Module: SMT2 decision procedure for cprover state encoding

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// An external SMT2 solver as decision procedure for cprover's
/// state-encoding queries.

#include "cprover_smt2_dec.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>

cprover_smt2_dect::cprover_smt2_dect(
  const namespacet &_ns,
  solvert _solver,
  const std::string &_solver_binary_or_empty,
  message_handlert &_message_handler)
  : smt2_dect(
      _ns,
      "",
      "cprover",
      "ALL",
      _solver,
      _solver_binary_or_empty,
      _message_handler)
{
  add_address_converters();
}

void cprover_smt2_dect::add_address_converters()
{
  set_converter(
    ID_object_address,
    [this](const exprt &expr)
    {
      const auto &object_address_expr = to_object_address_expr(expr);
      convert_address_of_rec(
        object_address_expr.object_expr(), object_address_expr.type());
    });

  // Pointer arithmetic in smt2_convt only changes the offset part of the
  // pointer, which keeps the object of the base address.
  set_converter(
    ID_field_address,
    [this](const exprt &expr)
    {
      const auto &field_address_expr = to_field_address_expr(expr);
      const typet &compound_type = field_address_expr.compound_type();

      if(compound_type.id() == ID_struct_tag)
      {
        const auto offset = member_offset(
          ns.follow_tag(to_struct_tag_type(compound_type)),
          field_address_expr.component_name(),
          ns);
        CHECK_RETURN(offset.has_value());

        const signedbv_typet offset_type{field_address_expr.type().get_width()};
        const plus_exprt byte_address{
          typecast_exprt{field_address_expr.base(), pointer_type(char_type())},
          from_integer(*offset, offset_type)};
        convert_expr(typecast_exprt{byte_address, field_address_expr.type()});
      }
      else if(compound_type.id() == ID_union_tag)
      {
        // all fields have offset 0
        convert_expr(typecast_exprt::conditional_cast(
          field_address_expr.base(), field_address_expr.type()));
      }
      else
      {
        INVARIANT(
          false, "field address expressions operate on struct or union");
      }
    });

  set_converter(
    ID_element_address,
    [this](const exprt &expr)
    {
      const auto &element_address_expr = to_element_address_expr(expr);
      const signedbv_typet index_type{element_address_expr.type().get_width()};
      // the type of the sum determines the element size
      convert_expr(plus_exprt{
        typecast_exprt::conditional_cast(
          element_address_expr.base(), element_address_expr.type()),
        typecast_exprt::conditional_cast(
          element_address_expr.index(), index_type)});
    });
}
