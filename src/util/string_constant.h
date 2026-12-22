/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_UTIL_STRING_CONSTANT_H
#define CPROVER_UTIL_STRING_CONSTANT_H

#include "mp_arith.h"
#include "std_expr.h"

#include <optional>

class string_constantt : public nullary_exprt
{
public:
  explicit string_constantt(const irep_idt &);

  void value(const irep_idt &);

  const irep_idt &value() const
  {
    return get(ID_value);
  }

  array_exprt to_array_expr() const;

  const typet &char_type() const
  {
    return type().element_type();
  }

  const array_typet &type() const;
  array_typet &type();
};

template <>
inline bool can_cast_expr<string_constantt>(const exprt &base)
{
  return base.id() == ID_string_constant;
}

inline void validate_expr(const string_constantt &expr)
{
  validate_operands(expr, 0, "String constants must not have operands");
}

inline const string_constantt &to_string_constant(const exprt &expr)
{
  PRECONDITION(expr.id() == ID_string_constant);
  return static_cast<const string_constantt &>(expr);
}

inline const string_constantt &to_string_constant(const typet &type)
{
  return to_string_constant((const exprt &)type);
}

inline string_constantt &to_string_constant(exprt &expr)
{
  PRECONDITION(expr.id() == ID_string_constant);
  return static_cast<string_constantt &>(expr);
}

inline string_constantt &to_string_constant(typet &type)
{
  return to_string_constant((exprt &)type);
}

/// If \p expr points into a string literal at a constant offset, return what
/// `strlen` computes for it: the number of bytes from the offset up to, but
/// not including, the first NUL.  The accepted forms are
/// - `address_of(index(string_constant, offset))`, which is what
///   array-to-pointer decay produces, with an offset that is at most the
///   length of the literal;
/// - `p + c` and `c + p`, with `p` of one of these forms, `c` a constant, and
///   the sum a pointer to void or to a type of the width of char;
/// - typecasts between such pointers;
/// - comma operators whose left operand has no side effects and reads no
///   volatile object, with a right operand of one of these forms, or with
///   the string literal as right operand where it is the array of the index.
///
/// Returns an empty optional for anything else (a conditional between
/// literals, a non-constant or out-of-bounds offset, a typecast between a
/// pointer and an integer or to a pointer to a wider type, or a non-literal
/// argument), so that callers do not fold to a wrong constant.  Callers need
/// not simplify \p expr, but simplifying it first makes more forms match.
std::optional<mp_integer> string_literal_length(const exprt &expr);

#endif // CPROVER_ANSI_C_STRING_CONSTANT_H
