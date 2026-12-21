/*******************************************************************\

Module: C Language Conversion

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// C Language Conversion

#include "convert_character_literal.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/exception_utils.h>
#include <util/unescape_string.h>

#include <climits>

/// The value of a character literal with the prefix \p prefix (L, u or U)
/// that contains more than one character, as the compiler of
/// `config.ansi_c.mode` gives it.
///
/// C11 6.4.4.4p11 leaves the value implementation-defined.  In C++, such a
/// literal with prefix u or U is ill-formed, and one with prefix L is
/// conditionally-supported with an implementation-defined value (C++11
/// [lex.ccon]/2) up to C++20, and ill-formed from C++23 on (P2362R3).
///
/// Measured with GCC 10 to 16, Clang 14 to 23 and Visual Studio 19.51:
/// GCC gives the last character, except that it rejects a prefix u or U in
/// C++, and, from GCC 13 on, a prefix L in C++23 and later; Clang rejects
/// all of these literals; Visual Studio gives the first character of an L
/// literal, except with /std:c++latest, and rejects a u or U literal.  Other
/// flavours are treated like GCC (not measured).
/// \param prefix: L, u or U
/// \param value: the characters, at least two
/// \param cpp: the literal is C++ rather than C
/// \param source_location: the location of the literal
/// \return the value
static char32_t multi_character_value(
  char prefix,
  const std::basic_string<char32_t> &value,
  bool cpp,
  const source_locationt &source_location)
{
  PRECONDITION(value.size() >= 2);

  using flavourt = configt::ansi_ct::flavourt;
  const flavourt flavour = config.ansi_c.mode;

  if(
    flavour == flavourt::CLANG ||
    (prefix != 'L' && (cpp || flavour == flavourt::VISUAL_STUDIO)) ||
    (cpp && config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP23))
  {
    throw invalid_source_file_exceptiont{
      "multi-character literal cannot have an encoding prefix",
      source_location};
  }

  return flavour == flavourt::VISUAL_STUDIO ? value.front() : value.back();
}

exprt convert_character_literal(
  const std::string &src,
  bool cpp,
  const source_locationt &source_location)
{
  PRECONDITION(src.size() >= 2);

  exprt result;

  const unescape_optionst options = unescape_optionst::from_config(cpp);

  if(src[0]=='L' || src[0]=='u' || src[0]=='U')
  {
    PRECONDITION(src[1] == '\'');
    PRECONDITION(src[src.size() - 1] == '\'');

    // the width of wchar_t, char16_t or char32_t
    const std::size_t unit_width = src[0] == 'L'   ? config.ansi_c.wchar_t_width
                                   : src[0] == 'u' ? 16
                                                   : 32;
    std::basic_string<char32_t> value;
    try
    {
      value = unescape_wide_string(
        std::string(src, 2, src.size() - 3), unit_width, options);
    }
    catch(const invalid_input_exceptiont &e)
    {
      throw invalid_source_file_exceptiont{e.reason(), source_location};
    }
    // the parser rejects empty character constants
    CHECK_RETURN(!value.empty());

    // L is wchar_t, u is char16_t, U is char32_t (C11 6.4.4.4p9, C++11
    // [lex.ccon]/2), as for string literals
    const typet type = src[0] == 'L'   ? typet{wchar_t_type()}
                       : src[0] == 'u' ? typet{char16_t_type()}
                                       : typet{char32_t_type()};

    if(value.size() == 1)
    {
      result=from_integer(value[0], type);
    }
    else
    {
      result = from_integer(
        multi_character_value(src[0], value, cpp, source_location), type);
    }
  }
  else
  {
    PRECONDITION(src[0] == '\'');
    PRECONDITION(src[src.size() - 1] == '\'');

    std::string value;
    try
    {
      value = unescape_string(std::string(src, 1, src.size() - 2), options);
    }
    catch(const invalid_input_exceptiont &e)
    {
      throw invalid_source_file_exceptiont{e.reason(), source_location};
    }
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
      // int in C (C11 6.4.4.4p10), char in C++ (C++11 [lex.ccon]/1)
      if(!cpp)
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
