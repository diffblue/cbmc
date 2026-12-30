/*******************************************************************\

Module: ANSI-C Misc Utilities

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Misc Utilities

#include "c_misc.h"

#include <util/unicode.h>

#include <sstream>

/// \return whether \p code_point, which is beyond ASCII, is neither a control
///   character (U+0080 to U+009F) nor a noncharacter (U+FDD0 to U+FDEF and the
///   last two code points of each plane, such as U+FFFE and U+FFFF), so that
///   people can read it where it is written as it is
static bool is_printable_beyond_ascii(char32_t code_point)
{
  return code_point > 0x9f && !(code_point >= 0xfdd0 && code_point <= 0xfdef) &&
         (code_point & 0xfffe) != 0xfffe;
}

std::string MetaString(const std::string &in, bool escape_non_ascii)
{
  std::string result;
  result.reserve(in.size());

  // whether the previous character was written as an octal escape sequence
  bool last_was_numeric = false;

  for(std::size_t pos = 0; pos < in.size(); ++pos)
  {
    const auto c = static_cast<unsigned char>(in[pos]);

    // An octal escape sequence takes at most three octal digits in C, but
    // CBMC's own front-end takes all decimal digits that follow. End the
    // literal and start a new one ("string splicing") so that both read the
    // same.
    if(last_was_numeric && c >= '0' && c <= '9')
      result += "\" \"";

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
        // the bytes are not a well-formed encoding of a character, or the
        // character is a control character or noncharacter.
        const auto decoded = decode_utf8(in, pos);
        if(decoded.has_value() && is_printable_beyond_ascii(decoded->first))
        {
          result.append(in, pos, decoded->second);
          pos += decoded->second - 1;
          break;
        }
      }

      {
        // All other bytes as octal escape sequences: control characters,
        // bytes that do not encode a printable character, and, where
        // requested, all others beyond ASCII. Raw bytes only give back the
        // same bytes when the compiler's source and execution character sets
        // agree.
        std::ostringstream escape;
        escape << '\\' << std::oct;
        escape.width(3);
        escape.fill('0');
        escape << static_cast<unsigned>(c);
        result += escape.str();
        last_was_numeric = true;
      }
      break;
    }
  }

  return result;
}
