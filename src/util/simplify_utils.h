/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_UTIL_SIMPLIFY_UTILS_H
#define CPROVER_UTIL_SIMPLIFY_UTILS_H

#include "expr.h"

#include <string>

class array_exprt;
class namespacet;

bool sort_operands(exprt::operandst &operands);

bool join_operands(exprt &expr);

bool sort_and_join(exprt &expr);

/// Determine whether a typecast from \p from to \p to keeps all bits, i.e.,
/// reinterprets the bits rather than converting the value. Rewrites that
/// replace a bit-level operation by a typecast, or the other way round, are
/// only sound in this case.
///
/// This holds for the identity and for typecasts between unsignedbv, signedbv
/// and bv of the same width: an integer conversion that keeps the width keeps
/// the bits, and bv just names the bits. It does not hold for floatbv and
/// fixedbv, as typecasts between these and integer types convert the value,
/// nor for c_bool, as a typecast to c_bool turns any non-zero value into 1.
/// Typecasts between bv and floatbv keep the bits, but are not included as
/// callers would then create extractbits of floatbv type, which the SMT2 back
/// end does not convert to a floating-point term. Typecasts involving
/// pointers are not included as the back ends do not support extractbits of
/// pointer type. Leaving out further typecasts that keep the bits, such as
/// ones between bv and fixedbv or between integer types and c_enum or
/// c_bit_field (except for bit-fields of type _Bool, which convert like
/// c_bool), only means that fewer expressions are simplified.
/// \param from: type of the operand of the typecast
/// \param to: type of the typecast
/// \return True if the typecast just reinterprets the bits.
bool is_bit_reinterpretation(const typet &from, const typet &to);

// bit-level conversions
std::optional<exprt> bits2expr(
  const std::string &bits,
  const typet &type,
  bool little_endian,
  const namespacet &ns);

std::optional<std::string>
expr2bits(const exprt &, bool little_endian, const namespacet &ns);

/// Get char sequence from content field of a refined string expression
///
/// If `content` is of the form `&id[e]`, where `id` is an array-typed symbol
/// expression (and `e` is any expression), return the value of the symbol `id`
/// (as given by the `value` field of the symbol in the namespace `ns`);
/// otherwise return an empty optional.
///
/// \param content: content field of a refined string expression
/// \param ns: namespace
/// \return array expression representing the char sequence which forms the
///   content of the refined string expression, empty optional if the content
///   cannot be determined
std::optional<std::reference_wrapper<const array_exprt>>
try_get_string_data_array(const exprt &content, const namespacet &ns);

#endif // CPROVER_UTIL_SIMPLIFY_UTILS_H
