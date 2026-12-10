/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#include "boolbv.h"

bvt boolbvt::convert_mod(const mod_exprt &expr)
{
  if(expr.type().id()!=ID_unsignedbv &&
     expr.type().id()!=ID_signedbv)
    return conversion_failed(expr);

  std::size_t width=boolbv_width(expr.type());

  DATA_INVARIANT(
    expr.dividend().type().id() == expr.type().id(),
    "type of the dividend of a modulo operation shall equal the "
    "expression type");

  DATA_INVARIANT(
    expr.divisor().type().id() == expr.type().id(),
    "type of the divisor of a modulo operation shall equal the "
    "expression type");

  bv_utilst::representationt rep=
    expr.type().id()==ID_signedbv?bv_utilst::representationt::SIGNED:
                                  bv_utilst::representationt::UNSIGNED;

  const bvt &dividend_bv = convert_bv(expr.dividend(), width);
  const bvt &divisor_bv = convert_bv(expr.divisor(), width);

  bvt res, rem;

  bv_utils.divider(dividend_bv, divisor_bv, res, rem, rep);

  return rem;
}

bvt boolbvt::convert_floor_mod(const floor_mod_exprt &expr)
{
  if(expr.type().id() != ID_unsignedbv && expr.type().id() != ID_signedbv)
    return conversion_failed(expr);

  const std::size_t width = boolbv_width(expr.type());

  // The remainder of the truncating division has the sign of the dividend.
  // Converting it as a mod_exprt shares the divider with any mod_exprt over
  // the same operands, and lets bv_refinementt refine it.
  const bvt &remainder =
    convert_bv(mod_exprt{expr.dividend(), expr.divisor()}, width);

  // For unsigned operands, this is the floored remainder.
  if(expr.type().id() == ID_unsignedbv)
    return remainder;

  // When the remainder is non-zero and its sign differs from the sign of
  // the divisor, the floored remainder is the truncated remainder plus
  // the divisor. The sum does not overflow, as the result lies between
  // the divisor and zero.
  const bvt &divisor_bv = convert_bv(expr.divisor(), width);
  literalt remainder_is_zero = bv_utils.is_zero(remainder);
  literalt signs_differ = prop.lxor(remainder.back(), divisor_bv.back());
  literalt adjust = prop.land(!remainder_is_zero, signs_differ);

  bvt adjusted = bv_utils.add(remainder, divisor_bv);

  return bv_utils.select(adjust, adjusted, remainder);
}
