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

#include <algorithm>
#include <climits>
#include <vector>

/// The value of a character literal with the prefix \p prefix (L, u or U)
/// that has more than one code unit, as the compiler of
/// `config.ansi_c.mode` gives it: a literal with more than one character,
/// or with one character that needs more than one code unit, such as
/// u'\U0001F600', a surrogate pair in UTF-16.
///
/// C11 6.4.4.4p11 leaves the value implementation-defined.  In C++, such a
/// literal with prefix u or U is ill-formed, and one with prefix L is
/// conditionally-supported with an implementation-defined value (C++11
/// [lex.ccon]/2) up to C++20, and ill-formed from C++23 on (P2362R3).
///
/// Measured with GCC 10 to 16, Clang 14 to 23 and Visual Studio 19.51 for
/// more than one character, and with GCC 15.2, Clang 21.1 and Visual Studio
/// 19.50 for one character of more than one code unit: GCC gives the last
/// code unit, except that it rejects a prefix u or U in C++, and, from GCC
/// 13 on, a prefix L in C++23 and later; Clang rejects all of these
/// literals; Visual Studio gives the first code unit of an L literal,
/// except with /std:c++latest, and rejects a u or U literal.  So
/// u'\U0001F600' is 0xde00 with GCC in C, and L'\U0001F600' is 0xd83d with
/// Visual Studio, whose wchar_t has 16 bits.  Other flavours are treated
/// like GCC (not measured).  The messages are GCC's in all flavours.
/// \param prefix: L, u or U
/// \param characters: the code units of each character, at least two code
///   units in all
/// \param cpp: the literal is C++ rather than C
/// \param source_location: the location of the literal
/// \return the value
static char32_t multi_character_value(
  char prefix,
  const std::vector<std::basic_string<char32_t>> &characters,
  bool cpp,
  const source_locationt &source_location)
{
  PRECONDITION(
    characters.size() >= 2 ||
    (characters.size() == 1 && characters.front().size() >= 2));

  using flavourt = configt::ansi_ct::flavourt;
  const flavourt flavour = config.ansi_c.mode;

  if(
    flavour == flavourt::CLANG ||
    (prefix != 'L' && (cpp || flavour == flavourt::VISUAL_STUDIO)) ||
    (cpp && config.cpp.cpp_standard >= configt::cppt::cpp_standardt::CPP23))
  {
    throw invalid_source_file_exceptiont{
      characters.size() == 1
        ? "character not encodable in a single code unit"
        : "multi-character literal cannot have an encoding prefix",
      source_location};
  }

  return flavour == flavourt::VISUAL_STUDIO ? characters.front().front()
                                            : characters.back().back();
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
    std::vector<std::basic_string<char32_t>> characters;
    try
    {
      characters = unescape_characters(
        std::string(src, 2, src.size() - 3), unit_width, options);
    }
    catch(const invalid_input_exceptiont &e)
    {
      throw invalid_source_file_exceptiont{e.reason(), source_location};
    }
    // the parser rejects empty character constants
    CHECK_RETURN(!characters.empty());

    // L is wchar_t, u is char16_t, U is char32_t (C11 6.4.4.4p9, C++11
    // [lex.ccon]/2), as for string literals
    const typet type = src[0] == 'L'   ? typet{wchar_t_type()}
                       : src[0] == 'u' ? typet{char16_t_type()}
                                       : typet{char32_t_type()};

    if(characters.size() == 1 && characters.front().size() == 1)
      result = from_integer(characters.front().front(), type);
    else
    {
      result = from_integer(
        multi_character_value(src[0], characters, cpp, source_location), type);
    }
  }
  else
  {
    PRECONDITION(src[0] == '\'');
    PRECONDITION(src[src.size() - 1] == '\'');

    std::vector<std::basic_string<char32_t>> characters;
    try
    {
      characters = unescape_characters(
        std::string(src, 1, src.size() - 2), CHAR_BIT, options);
    }
    catch(const invalid_input_exceptiont &e)
    {
      throw invalid_source_file_exceptiont{e.reason(), source_location};
    }
    // the parser rejects empty character constants
    CHECK_RETURN(!characters.empty());

    // the bytes
    std::string value;
    for(const auto &character : characters)
      value.append(character.begin(), character.end());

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
    else if(
      config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG &&
      std::any_of(
        characters.begin(),
        characters.end(),
        [](const auto &character) { return character.size() > 1; }))
    {
      // gcc and Visual Studio make 'é' in a UTF-8 file the multi-character
      // constant 0xc3a9, and clang rejects it; clang's message, as gcc has
      // only a warning ("multi-character character constant")
      throw invalid_source_file_exceptiont{
        "character too large for enclosing character literal type",
        source_location};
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
