/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>

#include "boolbv.h"

bvt boolbvt::convert_shift(const binary_exprt &expr)
{
  const irep_idt &type_id=expr.type().id();

  if(type_id!=ID_unsignedbv &&
     type_id!=ID_signedbv &&
     type_id!=ID_floatbv &&
     type_id!=ID_pointer &&
     type_id!=ID_bv &&
     type_id!=ID_verilog_signedbv &&
     type_id!=ID_verilog_unsignedbv)
    return conversion_failed(expr);

  // A distance without a numeric interpretation, such as one of type bv, is
  // not supported (see shift_exprt).
  if(!is_shift_distance_type(expr.op1().type()))
    return conversion_failed(expr);

  std::size_t width=boolbv_width(expr.type());

  const bvt &op = convert_bv(expr.op0(), width);

  bv_utilst::shiftt shift;

  if(expr.id()==ID_shl)
    shift=bv_utilst::shiftt::SHIFT_LEFT;
  else if(expr.id()==ID_ashr)
    shift=bv_utilst::shiftt::SHIFT_ARIGHT;
  else if(expr.id()==ID_lshr)
    shift=bv_utilst::shiftt::SHIFT_LRIGHT;
  else if(expr.id()==ID_rol)
    shift=bv_utilst::shiftt::ROTATE_LEFT;
  else if(expr.id()==ID_ror)
    shift=bv_utilst::shiftt::ROTATE_RIGHT;
  else
    UNREACHABLE;

  // we optimise for the special case where the shift distance
  // is a constant

  if(expr.op1().is_constant())
  {
    const typet &distance_type = expr.op1().type();
    mp_integer i = numeric_cast_v<mp_integer>(to_constant_expr(expr.op1()));

    // The distance is read as an unsigned number (see shift_exprt), as the
    // symbolic path below reads the distance bits: a negative constant of a
    // bit-vector type stands for its bit pattern. An integer or natural has
    // no bit pattern, and a negative one stands for a distance of at least
    // the width.
    if(
      i < 0 && distance_type.id() != ID_integer &&
      distance_type.id() != ID_natural)
    {
      i += power(2, boolbv_width(distance_type));
    }

    std::size_t distance;

    if(width == 0)
      distance = 0;
    else
    {
      // Verilog types use two literals per bit
      const mp_integer bits =
        type_id == ID_verilog_signedbv || type_id == ID_verilog_unsignedbv
          ? 2 * i
          : i;

      if(
        shift == bv_utilst::shiftt::ROTATE_LEFT ||
        shift == bv_utilst::shiftt::ROTATE_RIGHT)
      {
        // rotating by the width is the identity; a negative integer distance
        // rotates by its remainder in 0 to width - 1
        mp_integer remainder = bits % mp_integer{width};
        if(remainder < 0)
          remainder += width;
        distance = numeric_cast_v<std::size_t>(remainder);
      }
      else
      {
        // shifting by at least the width shifts all bits out, as does a
        // negative integer distance; clamp so that a large distance does not
        // overflow std::size_t
        distance = bits < 0 || bits >= mp_integer{width}
                     ? width
                     : numeric_cast_v<std::size_t>(bits);
      }
    }

    return bv_utils.shift(op, shift, distance);
  }
  else
  {
    // The propositional encoding has no unbounded integers: boolbv_width
    // gives 1 for integer and natural, so the distance would be a single
    // literal that does not stand for its value.
    const irep_idt &distance_type_id = expr.op1().type().id();
    if(distance_type_id == ID_integer || distance_type_id == ID_natural)
      return conversion_failed(expr);

    const bvt &distance=convert_bv(expr.op1());
    return bv_utils.shift(op, shift, distance);
  }
}
