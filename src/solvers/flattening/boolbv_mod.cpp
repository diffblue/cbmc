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

  std::size_t width = boolbv_width(expr.type());

  DATA_INVARIANT(
    expr.dividend().type().id() == expr.type().id(),
    "type of the dividend of a floored modulo operation shall equal the "
    "expression type");

  DATA_INVARIANT(
    expr.divisor().type().id() == expr.type().id(),
    "type of the divisor of a floored modulo operation shall equal the "
    "expression type");

  bool is_signed = expr.type().id() == ID_signedbv;

  bv_utilst::representationt rep = is_signed
                                     ? bv_utilst::representationt::SIGNED
                                     : bv_utilst::representationt::UNSIGNED;

  const bvt &dividend_bv = convert_bv(expr.dividend(), width);
  const bvt &divisor_bv = convert_bv(expr.divisor(), width);

  bvt quotient, remainder;

  bv_utils.divider(dividend_bv, divisor_bv, quotient, remainder, rep);

  // the remainder of the truncating division has the sign of the
  // dividend, which is what is wanted for unsigned operands
  if(!is_signed)
    return remainder;

  // When the remainder is non-zero and its sign differs from the sign of
  // the divisor, the floored remainder is the truncated remainder plus
  // the divisor. The sum does not overflow, as the result lies between
  // the divisor and zero.
  literalt remainder_is_zero = bv_utils.is_zero(remainder);
  literalt signs_differ = prop.lxor(remainder.back(), divisor_bv.back());
  literalt adjust = prop.land(!remainder_is_zero, signs_differ);

  bvt adjusted = bv_utils.add(remainder, divisor_bv);

  return bv_utils.select(adjust, adjusted, remainder);
}
