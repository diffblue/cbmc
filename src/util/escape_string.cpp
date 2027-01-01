/*******************************************************************\

Module: Escape Sequences of C Literals

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Writing strings as the text of C string literals, using escape sequences

#include "escape_string.h"

#include "invariant.h"
#include "unicode.h"

#include <optional>
#include <sstream>
#include <utility>

/// \return whether \p c is a decimal digit, or, if \p hex is set, a
///   hexadecimal digit
static bool is_digit(char32_t c, bool hex)
{
  return (c >= '0' && c <= '9') ||
         (hex && ((c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')));
}

/// The encoding of the code units of a string
enum class encodingt
{
  UTF8,
  UTF16,
  UTF32
};

/// Decode the character that the code units of \p in starting at \p pos
/// encode.
/// \param in: code units
/// \param pos: position of the first code unit of the character
/// \param encoding: encoding of the code units
/// \return the code point and the number of code units that encode it, or an
///   empty optional if the code units do not start with a well-formed
///   encoding of a character
static std::optional<std::pair<char32_t, std::size_t>> decode(
  const std::basic_string<char32_t> &in,
  std::size_t pos,
  encodingt encoding)
{
  const char32_t c = in[pos];
  switch(encoding)
  {
  case encodingt::UTF8:
  {
    std::string bytes;
    for(std::size_t i = pos; i < in.size() && i < pos + 4; ++i)
      bytes.push_back(static_cast<char>(in[i]));
    return decode_utf8(bytes, 0);
  }
  case encodingt::UTF16:
    if(
      c >= 0xd800 && c <= 0xdbff && pos + 1 < in.size() &&
      in[pos + 1] >= 0xdc00 && in[pos + 1] <= 0xdfff)
    {
      return {{0x10000 + ((c - 0xd800) << 10) + (in[pos + 1] - 0xdc00), 2}};
    }
    else if(c > 0xffff || (c >= 0xd800 && c <= 0xdfff))
      return {};
    else
      return {{c, 1}};
  case encodingt::UTF32:
    if(c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff))
      return {};
    else
      return {{c, 1}};
  }

  UNREACHABLE;
}

/// \return whether \p code_point, which is beyond ASCII, is neither a control
///   character (U+0080 to U+009F) nor a noncharacter (U+FDD0 to U+FDEF and the
///   last two code points of each plane, such as U+FFFE and U+FFFF), so that
///   people can read it where it is written as it is
static bool is_printable_beyond_ascii(char32_t code_point)
{
  return code_point > 0x9f && !(code_point >= 0xfdd0 && code_point <= 0xfdef) &&
         (code_point & 0xfffe) != 0xfffe;
}

/// Escape the code units of a string for use in a C string literal, as
/// documented for \ref escape_string and \ref escape_wide_string.
/// \param in: the code units, without the terminating zero
/// \param encoding: the encoding of the code units; octal escape sequences
///   are used for UTF-8, hexadecimal ones for the others
/// \param prefix: the prefix of the string literal
/// \param escape_non_ascii: write all code units beyond ASCII as escape
///   sequences
/// \return the escaped string, to be enclosed in double quotes
static std::string escape_code_units(
  const std::basic_string<char32_t> &in,
  encodingt encoding,
  const std::string &prefix,
  bool escape_non_ascii)
{
  const bool hex = encoding != encodingt::UTF8;

  std::string result;
  result.reserve(in.size());

  // whether the previous code unit was written as a numeric escape sequence
  bool last_was_numeric = false;

  for(std::size_t pos = 0; pos < in.size(); ++pos)
  {
    const char32_t c = in[pos];

    // A hexadecimal escape sequence takes all hexadecimal digits that follow.
    // An octal one takes at most three octal digits in C, but CBMC's own
    // front-end takes all decimal digits that follow. End the literal and
    // start a new one ("string splicing") so that all read the same. Repeat
    // the prefix, as CBMC's front-end reads the escape sequences of a string
    // literal without one as those of a narrow string.
    if(last_was_numeric && is_digit(c, hex))
      result += "\" " + prefix + '"';

    last_was_numeric = false;

    switch(c)
    {
    case '"':
      result += "\\\"";
      break;
    case '\\':
      result += "\\\\";
      break;
    case '\n':
      result += "\\n";
      break;
    case '\t':
      result += "\\t";
      break;
    case '\r':
      result += "\\r";
      break;
    case '\f':
      result += "\\f";
      break;
    case '\b':
      result += "\\b";
      break;
    case '\v':
      result += "\\v";
      break;
    case '\a':
      result += "\\a";
      break;
    case '?':
      // Before C23, ?? followed by one of =(/)'<!>- is a trigraph. Never
      // write two consecutive question marks.
      if(!result.empty() && result.back() == '?')
        result += "\\?";
      else
        result += '?';
      break;
    case 0:
      result += "\\0";
      last_was_numeric = true;
      break;
    default:
      if(c >= ' ' && c <= '~')
      {
        result += static_cast<char>(c);
        break;
      }

      if(c >= 0x80 && !escape_non_ascii)
      {
        // Characters beyond ASCII as UTF-8, which people can read, unless
        // the code units are not a well-formed encoding of a character, or
        // the character is a control character or noncharacter.
        const auto decoded = decode(in, pos, encoding);
        if(decoded.has_value() && is_printable_beyond_ascii(decoded->first))
        {
          result += utf32_native_endian_to_utf8(
            std::basic_string<char32_t>(1, decoded->first));
          pos += decoded->second - 1;
          break;
        }
      }

      {
        // All other code units as numeric escape sequences: control
        // characters, code units that do not encode a printable character,
        // and, where requested, all others beyond ASCII. Raw bytes only give
        // back the same code units when the compiler's source and execution
        // character sets agree, and compilers reject invalid UTF-8 in wide
        // string literals.
        std::ostringstream escape;
        if(hex)
          escape << "\\x" << std::hex << static_cast<unsigned long>(c);
        else
        {
          escape << '\\' << std::oct;
          escape.width(3);
          escape.fill('0');
          escape << static_cast<unsigned>(c);
        }
        result += escape.str();
        last_was_numeric = true;
      }
      break;
    }
  }

  return result;
}

std::string escape_string(const std::string &in, bool escape_non_ascii)
{
  std::basic_string<char32_t> code_units;
  code_units.reserve(in.size());

  for(const char c : in)
    code_units.push_back(static_cast<unsigned char>(c));

  return escape_code_units(code_units, encodingt::UTF8, "", escape_non_ascii);
}

std::string escape_wide_string(
  const std::basic_string<char32_t> &in,
  const std::string &prefix,
  std::size_t width,
  bool escape_non_ascii)
{
  return escape_code_units(
    in,
    width == 16 ? encodingt::UTF16 : encodingt::UTF32,
    prefix,
    escape_non_ascii);
}
