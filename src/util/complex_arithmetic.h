/*******************************************************************\

Module: Arithmetic on Complex Numbers

Author: Kiro

\*******************************************************************/

/// \file
/// The arithmetic operations on complex numbers in terms of operations on
/// their parts

#ifndef CPROVER_UTIL_COMPLEX_ARITHMETIC_H
#define CPROVER_UTIL_COMPLEX_ARITHMETIC_H

#include "expr.h"

#include <utility>

/// The real and imaginary parts of the result of the arithmetic operation
/// \p id (ID_plus, ID_minus, ID_mult or ID_div) on the complex numbers
/// (\p lhs_real, \p lhs_imag) and (\p rhs_real, \p rhs_imag), as CBMC
/// defines it: part by part for addition and subtraction, and
/// (a + bi)(c + di) = (ac - bd) + (bc + ad)i and
/// (a + bi)/(c + di) = ((ac + bd) + (bc - ad)i)/(cc + dd) for
/// multiplication and division. If \p rounding_mode is not nil, the
/// operations on the parts are floating-point operations with that
/// rounding mode (ieee_float_op_exprt); otherwise they are plain
/// operations. remove_complex lowers complex arithmetic with this
/// function, and the simplifier folds complex constants with it, so that
/// both agree.
std::pair<exprt, exprt> complex_arithmetic(
  const irep_idt &id,
  const exprt &lhs_real,
  const exprt &lhs_imag,
  const exprt &rhs_real,
  const exprt &rhs_imag,
  const exprt &rounding_mode);

#endif // CPROVER_UTIL_COMPLEX_ARITHMETIC_H
