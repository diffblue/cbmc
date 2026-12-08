/*******************************************************************\

Module: Arithmetic on Complex Numbers

Author: Kiro

\*******************************************************************/

/// \file
/// The arithmetic operations on complex numbers in terms of operations on
/// their parts

#include "complex_arithmetic.h"

#include "floatbv_expr.h"
#include "invariant.h"
#include "std_expr.h"

std::pair<exprt, exprt> complex_arithmetic(
  const irep_idt &id,
  const exprt &lhs_real,
  const exprt &lhs_imag,
  const exprt &rhs_real,
  const exprt &rhs_imag,
  const exprt &rounding_mode)
{
  auto operation =
    [&rounding_mode](const exprt &lhs, const irep_idt &op, const exprt &rhs)
  {
    if(rounding_mode.is_nil())
      return exprt{binary_exprt{lhs, op, rhs, lhs.type()}};
    return exprt{ieee_float_op_exprt{
      lhs,
      op == ID_plus    ? ID_floatbv_plus
      : op == ID_minus ? ID_floatbv_minus
      : op == ID_mult  ? ID_floatbv_mult
                       : ID_floatbv_div,
      rhs,
      rounding_mode}};
  };

  if(id == ID_plus || id == ID_minus)
  {
    return {
      operation(lhs_real, id, rhs_real), operation(lhs_imag, id, rhs_imag)};
  }
  else if(id == ID_mult)
  {
    return {
      operation(
        operation(lhs_real, ID_mult, rhs_real),
        ID_minus,
        operation(lhs_imag, ID_mult, rhs_imag)),
      operation(
        operation(lhs_imag, ID_mult, rhs_real),
        ID_plus,
        operation(lhs_real, ID_mult, rhs_imag))};
  }
  else
  {
    PRECONDITION(id == ID_div);
    const exprt numerator_real = operation(
      operation(lhs_real, ID_mult, rhs_real),
      ID_plus,
      operation(lhs_imag, ID_mult, rhs_imag));
    const exprt numerator_imag = operation(
      operation(lhs_imag, ID_mult, rhs_real),
      ID_minus,
      operation(lhs_real, ID_mult, rhs_imag));
    const exprt denominator = operation(
      operation(rhs_real, ID_mult, rhs_real),
      ID_plus,
      operation(rhs_imag, ID_mult, rhs_imag));
    return {
      operation(numerator_real, ID_div, denominator),
      operation(numerator_imag, ID_div, denominator)};
  }
}
