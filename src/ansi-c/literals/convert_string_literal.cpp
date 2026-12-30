/*******************************************************************\

Module: C/C++ Language Conversion

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// C/C++ Language Conversion

#include "convert_string_literal.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/exception_utils.h>
#include <util/string_constant.h>
#include <util/unescape_string.h>

#include <vector>

exprt convert_string_literal(
  const std::string &src,
  bool cpp,
  const source_locationt &source_location)
{
  // note that 'src' could be a concatenation of string literals,
  // e.g., something like "asd" "xyz".
  // If one of them has an encoding prefix, all of them are treated as
  // having it (C11 6.4.5p5): "a" L"b" is L"ab", and L"a" "\x100" holds
  // the code unit 0x100. gcc and clang reject different prefixes.
  std::string prefix;
  std::vector<std::string> texts;

  for(std::size_t i = 0; i < src.size(); i++)
  {
    // skip whitespace/newline
    if(src[i] != 'L' && src[i] != 'u' && src[i] != 'U' && src[i] != '"')
      continue;

    // find start of sequence
    const std::size_t quote = src.find('"', i);
    CHECK_RETURN(quote != std::string::npos);

    const std::string this_prefix = src.substr(i, quote - i);
    if(!this_prefix.empty())
    {
      if(!prefix.empty() && this_prefix != prefix)
      {
        throw invalid_source_file_exceptiont{
          "unsupported non-standard concatenation of string literals",
          source_location};
      }
      prefix = this_prefix;
    }

    // find end of sequence, considering escaping
    std::size_t j = quote + 1;
    for(; j < src.size() && src[j] != '"'; ++j)
      if(src[j] == '\\') // skip next character
        ++j;

    INVARIANT(j < src.size(), "non-terminated string constant '" + src + "'");

    texts.push_back(src.substr(quote + 1, j - quote - 1));
    i = j;
  }

  const unescape_optionst options = unescape_optionst::from_config(cpp);

  try
  {
    if(prefix.empty() || prefix == "u8")
    {
      // UTF-8 code units, in u8 literals too (C11 6.4.5p6). clang rejects a
      // u8 literal whose source characters are no valid UTF-8; gcc keeps
      // their bytes, as both do in an ordinary literal.
      unescape_optionst narrow_options = options;
      narrow_options.reject_invalid_utf8 =
        prefix == "u8" &&
        config.ansi_c.mode == configt::ansi_ct::flavourt::CLANG;

      std::string value;
      for(const auto &text : texts)
        value += unescape_string(text, narrow_options);

      string_constantt result{value};
      // C23 6.4.5p6 gives the elements of a u8 string literal type char8_t,
      // which is unsigned char (7.30), where C11 and C17, and C++ up to
      // C++17, give them type char. C++20's char8_t is a distinct type,
      // which the C++ front end does not have.
      if(
        prefix == "u8" && !cpp &&
        config.ansi_c.c_standard >= configt::ansi_ct::c_standardt::C23)
      {
        result.type().element_type() = unsigned_char_type();
      }

      return std::move(result);
    }

    // L is wchar_t, u is char16_t, U is char32_t.
    typet subtype;
    std::size_t unit_width;

    switch(prefix[0])
    {
    case 'L':
      subtype = wchar_t_type();
      unit_width = config.ansi_c.wchar_t_width;
      break;
    case 'u':
      subtype = char16_t_type();
      unit_width = 16;
      break;
    case 'U':
      subtype = char32_t_type();
      unit_width = 32;
      break;
    default:
      UNREACHABLE;
    }

    std::basic_string<char32_t> value;
    for(const auto &text : texts)
      value += unescape_wide_string(text, unit_width, options);

    // add implicit trailing zero
    value.push_back(0);

    exprt result = exprt(ID_array);
    result.set(ID_C_string_constant, true);
    result.type() =
      array_typet(subtype, from_integer(value.size(), c_index_type()));

    result.operands().resize(value.size());
    for(std::size_t i = 0; i < value.size(); i++)
      result.operands()[i] = from_integer(value[i], subtype);

    return result;
  }
  catch(const invalid_input_exceptiont &e)
  {
    throw invalid_source_file_exceptiont{e.reason(), source_location};
  }
}
