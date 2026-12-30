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

/// Converts one string literal.
/// \param src: the literal as written, with its prefix and quotes
/// \param options: the choices of unescape_string where compilers differ
/// \return the code units of the literal, without a terminating zero
static std::basic_string<char32_t> convert_one_string_literal(
  const std::string &src,
  const unescape_optionst &options)
{
  PRECONDITION(src.size() >= 2);

  if(src[0]=='u' && src[1]=='8')
  {
    PRECONDITION(src[src.size() - 1] == '"');
    PRECONDITION(src[2] == '"');

    // UTF-8 code units, as in an ordinary string literal (C11 6.4.5p6):
    // "\377" is one byte, and so are the bytes of the UTF-8 source
    const std::string char_value =
      unescape_string(std::string(src, 3, src.size() - 4), options);

    // pad into wide string
    std::basic_string<char32_t> value;
    value.resize(char_value.size());
    for(std::size_t i = 0; i < char_value.size(); i++)
      value[i] = char_value[i];

    return value;
  }
  else if(src[0]=='L' || src[0]=='u' || src[0]=='U')
  {
    PRECONDITION(src[src.size() - 1] == '"');
    PRECONDITION(src[1] == '"');

    // the width of wchar_t, char16_t or char32_t
    const std::size_t unit_width = src[0] == 'L'   ? config.ansi_c.wchar_t_width
                                   : src[0] == 'u' ? 16
                                                   : 32;
    return unescape_wide_string(
      std::string(src, 2, src.size() - 3), unit_width, options);
  }
  else
  {
    PRECONDITION(src[0] == '"');
    PRECONDITION(src[src.size() - 1] == '"');

    std::string char_value =
      unescape_string(std::string(src, 1, src.size() - 2), options);

    // pad into wide string
    std::basic_string<char32_t> value;
    value.resize(char_value.size());
    for(std::size_t i=0; i<char_value.size(); i++)
      value[i]=char_value[i];

    return value;
  }
}

exprt convert_string_literal(
  const std::string &src,
  bool cpp,
  const source_locationt &source_location)
{
  // note that 'src' could be a concatenation of string literals,
  // e.g., something like "asd" "xyz".
  // GCC allows "asd" L"xyz"!

  std::basic_string<char32_t> value;

  const unescape_optionst options = unescape_optionst::from_config(cpp);

  char wide=0;

  for(std::size_t i=0; i<src.size(); i++)
  {
    char ch=src[i];

    // skip whitespace/newline
    if(ch!='L' && ch!='u' && ch!='U' && ch!='"')
      continue;

    if(ch=='L')
      wide=ch;
    if((ch=='u' || ch=='U') && i+1<src.size() && src[i+1]=='"')
      wide=ch;

    // find start of sequence
    std::size_t j=src.find('"', i);
    CHECK_RETURN(j != std::string::npos);

    // find end of sequence, considering escaping
    for(++j; j<src.size() && src[j]!='"'; ++j)
      if(src[j]=='\\') // skip next character
        ++j;

    INVARIANT(j < src.size(), "non-terminated string constant '" + src + "'");

    std::string tmp_src=std::string(src, i, j-i+1);
    try
    {
      value.append(convert_one_string_literal(tmp_src, options));
    }
    catch(const invalid_input_exceptiont &e)
    {
      throw invalid_source_file_exceptiont{e.reason(), source_location};
    }
    i=j;
  }

  if(wide!=0)
  {
    // add implicit trailing zero
    value.push_back(0);

    // L is wchar_t, u is char16_t, U is char32_t.
    typet subtype;

    switch(wide)
    {
    case 'L': subtype=wchar_t_type(); break;
    case 'u': subtype=char16_t_type(); break;
    case 'U': subtype=char32_t_type(); break;
    default:
      UNREACHABLE;
    }

    exprt result=exprt(ID_array);
    result.set(ID_C_string_constant, true);
    result.type() =
      array_typet(subtype, from_integer(value.size(), c_index_type()));

    result.operands().resize(value.size());
    for(std::size_t i=0; i<value.size(); i++)
      result.operands()[i]=from_integer(value[i], subtype);

    return result;
  }
  else
  {
    std::string char_value;

    char_value.resize(value.size());

    for(std::size_t i=0; i<value.size(); i++)
    {
      // Loss of data here if value[i]>255.
      // gcc issues a warning in this case.
      char_value[i]=value[i];
    }

    return string_constantt(char_value);
  }
}
