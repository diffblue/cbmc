/*******************************************************************\

Module: C Language Conversion

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// C Language Conversion

#include "convert_character_literal.h"

#include <climits>

#include <util/arith_tools.h>
#include <util/c_types.h>

#include "unescape_string.h"

exprt convert_character_literal(
  const std::string &src,
  bool force_integer_type,
  const source_locationt &source_location)
{
  PRECONDITION(src.size() >= 2);

  exprt result;

  if(src[0] == 'u' && src[1] == '8')
  {
    // C23 6.4.4.4: a UTF-8 character constant has type char8_t, which is
    // unsigned char, and its value must be encodable as a single UTF-8
    // code unit.
    PRECONDITION(src.size() >= 5);
    PRECONDITION(src[2] == '\'');
    PRECONDITION(src[src.size() - 1] == '\'');

    // unescape_string yields UTF-8 code units: a multi-byte source
    // character or a universal character name beyond U+007F yields more
    // than one code unit, just like more than one character does.
    const std::string value =
      unescape_string(std::string(src, 3, src.size() - 4));
    // the parser rejects empty character constants
    CHECK_RETURN(!value.empty());

    if(value.size() != 1)
    {
      throw invalid_source_file_exceptiont{
        "UTF-8 character constant must be a single character encodable in a "
        "single code unit",
        source_location};
    }

    result =
      from_integer(static_cast<unsigned char>(value[0]), unsigned_char_type());
  }
  else if(src[0] == 'L' || src[0] == 'u' || src[0] == 'U')
  {
    PRECONDITION(src[1] == '\'');
    PRECONDITION(src[src.size() - 1] == '\'');

    std::basic_string<char32_t> value =
      unescape_wide_string(std::string(src, 2, src.size() - 3));
    // the parser rejects empty character constants
    CHECK_RETURN(!value.empty());

    // L is wchar_t, u is char16_t, U is char32_t
    typet type=wchar_t_type();

    if(value.size() == 1)
    {
      result=from_integer(value[0], type);
    }
    else if(value.size()>=2 && value.size()<=4)
    {
      // TODO: need to double-check. GCC seems to say that each
      // character is wchar_t wide.
      mp_integer x=0;

      for(unsigned i=0; i<value.size(); i++)
      {
        mp_integer z=(unsigned char)(value[i]);
        z = z << ((value.size() - i - 1) * CHAR_BIT);
        x+=z;
      }

      // always wchar_t
      result=from_integer(x, type);
    }
    else
      throw invalid_source_file_exceptiont{
        "wide literals with " + std::to_string(value.size()) +
          " characters are not supported",
        source_location};
  }
  else
  {
    PRECONDITION(src[0] == '\'');
    PRECONDITION(src[src.size() - 1] == '\'');

    std::string value=
      unescape_string(std::string(src, 1, src.size()-2));
    // the parser rejects empty character constants
    CHECK_RETURN(!value.empty());

    if(value.size() == 1)
    {
      // C11 6.4.4.4p10 and p13: the value is that of a char object holding
      // the byte, e.g., '\xff' is -1 if char is signed and 255 if it is
      // unsigned. Use the target's char, not the host's: value[0] is a
      // host char.
      const constant_exprt char_value =
        from_integer(static_cast<unsigned char>(value[0]), char_type());
      if(force_integer_type)
      {
        result = from_integer(
          numeric_cast_v<mp_integer>(char_value), signed_int_type());
      }
      else
        result = char_value;
    }
    else if(value.size()>=2 && value.size()<=4)
    {
      mp_integer x=0;

      for(unsigned i=0; i<value.size(); i++)
      {
        mp_integer z=(unsigned char)(value[i]);
        z = z << ((value.size() - i - 1) * CHAR_BIT);
        x+=z;
      }

      // always integer, never char!
      result=from_integer(x, signed_int_type());
    }
    else
      throw invalid_source_file_exceptiont{
        "literals with " + std::to_string(value.size()) +
          " characters are not supported",
        source_location};
  }

  result.add_source_location() = source_location;
  return result;
}
