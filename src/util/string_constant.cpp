/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "string_constant.h"

#include "arith_tools.h"
#include "bitvector_types.h"
#include "c_types.h"
#include "config.h"
#include "expr_util.h"
#include "pointer_expr.h"
#include "std_expr.h"

static array_typet make_type(const irep_idt &value)
{
  exprt size_expr = from_integer(value.size() + 1, c_index_type());
  return array_typet(char_type(), size_expr);
}

string_constantt::string_constantt(const irep_idt &_value)
  : nullary_exprt(ID_string_constant, make_type(_value))
{
  value(_value);
}

void string_constantt::value(const irep_idt &_value)
{
  exprt::type() = make_type(_value);
  set(ID_value, _value);
}

const array_typet &string_constantt::type() const
{
  return to_array_type(exprt::type());
}

array_typet &string_constantt::type()
{
  return to_array_type(exprt::type());
}

/// convert string into array constant
array_exprt string_constantt::to_array_expr() const
{
  const std::string &str=get_string(ID_value);
  std::size_t string_size=str.size()+1; // we add the zero
  const typet &char_type = string_constantt::char_type();
  bool char_is_unsigned=char_type.id()==ID_unsignedbv;

  exprt size = from_integer(string_size, c_index_type());

  array_exprt dest({}, array_typet(char_type, size));

  dest.operands().resize(string_size);

  exprt::operandst::iterator it=dest.operands().begin();
  for(std::size_t i=0; i<string_size; i++, it++)
  {
    // Are we at the end? Do implicit zero.
    int ch=i==string_size-1?0:str[i];

    if(char_is_unsigned)
      ch = (unsigned char)ch;
    else
      ch = (signed char)ch;

    *it = from_integer(ch, char_type);
  }

  return std::move(dest).with_source_location(*this);
}

/// Whether evaluating \p expr may have an effect that folding it away would
/// lose: a side effect, or a read of a volatile object.
static bool has_effect(const exprt &expr)
{
  return has_subexpr(
    expr,
    [](const exprt &e)
    { return e.id() == ID_side_effect || e.type().get_bool(ID_C_volatile); });
}

/// Whether \p type is a pointer whose offsets count bytes: a pointer to void
/// (as a GNU extension) or to a type of the width of char.
static bool is_byte_pointer(const typet &type)
{
  if(type.id() != ID_pointer)
    return false;
  const typet &base = to_pointer_type(type).base_type();
  return base.id() == ID_empty ||
         ((base.id() == ID_signedbv || base.id() == ID_unsignedbv) &&
          to_bitvector_type(base).get_width() == config.ansi_c.char_width);
}

/// \return whether \p expr is a comma operator whose left operand has no
///   effect, which the value of the expression does not depend on
static bool is_comma_without_effect(const exprt &expr)
{
  return expr.id() == ID_comma && expr.operands().size() == 2 &&
         !has_effect(to_binary_expr(expr).op0());
}

/// Remove the typecasts between byte pointers (see is_byte_pointer), which
/// keep both the address and the unit of offsets, and the left operands of
/// comma operators that have no effect.
/// \return the remaining expression, or nullptr if \p expr is a typecast of
///   another kind, such as one between a pointer and an integer
static const exprt *skip_byte_pointer_casts(const exprt &expr)
{
  const exprt *result = &expr;
  while(true)
  {
    if(result->id() == ID_typecast)
    {
      const exprt &op = to_typecast_expr(*result).op();
      if(!is_byte_pointer(result->type()) || !is_byte_pointer(op.type()))
        return nullptr;
      result = &op;
    }
    else if(is_comma_without_effect(*result))
      result = &to_binary_expr(*result).op1();
    else
      return result;
  }
}

std::optional<mp_integer> string_literal_length(const exprt &expr)
{
  const exprt *current = skip_byte_pointer_casts(expr);
  if(current == nullptr)
    return {};

  // `literal + offset` or `offset + literal` with a constant offset, which
  // counts bytes as the sum is a byte pointer
  mp_integer offset = 0;
  if(
    current->id() == ID_plus && current->operands().size() == 2 &&
    is_byte_pointer(current->type()))
  {
    const exprt &op0 = to_plus_expr(*current).op0();
    const exprt &op1 = to_plus_expr(*current).op1();
    const bool pointer0 = op0.type().id() == ID_pointer;
    const auto summand = numeric_cast<mp_integer>(pointer0 ? op1 : op0);
    if(!summand.has_value())
      return {};
    offset = *summand;
    current = skip_byte_pointer_casts(pointer0 ? op0 : op1);
    if(current == nullptr)
      return {};
  }

  // `&literal[index]` with a constant index, which is what array-to-pointer
  // decay produces.  A choice between literals or a non-constant offset must
  // not fold to a constant.
  const auto address_of = expr_try_dynamic_cast<address_of_exprt>(*current);
  if(address_of == nullptr)
    return {};

  const auto index = expr_try_dynamic_cast<index_exprt>(address_of->object());
  if(index == nullptr)
    return {};

  // the C front-end makes `(e, "abc")` the array of the index
  const exprt *array = &index->array();
  while(is_comma_without_effect(*array))
    array = &to_binary_expr(*array).op1();

  const auto string = expr_try_dynamic_cast<string_constantt>(*array);
  if(string == nullptr)
    return {};

  const auto index_value = numeric_cast<mp_integer>(index->index());
  if(!index_value.has_value())
    return {};
  offset += *index_value;

  // the offset must be within the literal, including its terminating NUL
  const std::string value = id2string(string->value());
  if(offset < 0 || offset > mp_integer{value.size()})
    return {};

  // strlen counts the bytes up to (but not including) the first NUL, which
  // need not be the end of the stored literal (e.g. "a\0b" has length 1).
  const std::size_t start = numeric_cast_v<std::size_t>(offset);
  const std::size_t nul = value.find('\0', start);
  return mp_integer{(nul == std::string::npos ? value.size() : nul) - start};
}
