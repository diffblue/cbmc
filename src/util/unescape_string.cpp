/*******************************************************************\

Module: Escape Sequences of C Literals

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Escape sequences of C string and character literals

#include "unescape_string.h"

#include "exception_utils.h"
#include "invariant.h"
#include "unicode.h"

#include <cctype>

static void append_universal_char(unsigned int value, std::string &dest)
{
  std::basic_string<char32_t> value_str(1, value);

  // turn into utf-8
  const std::string utf8_value = utf32_native_endian_to_utf8(value_str);

  dest.append(utf8_value);
}

static void
append_universal_char(unsigned int value, std::basic_string<char32_t> &dest)
{
  dest.push_back(value);
}

/// \return whether \p ch is one of 0-9, a-f, A-F
static bool is_hex_digit(char ch)
{
  return (ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f') ||
         (ch >= 'A' && ch <= 'F');
}

/// \return whether \p ch is one of 0-7
static bool is_octal_digit(char ch)
{
  return ch >= '0' && ch <= '7';
}

/// \return the end of the longest sequence of at most \p max_digits
///   characters of \p src from \p start on that \p is_digit accepts
static std::size_t digits_end(
  const std::string &src,
  std::size_t start,
  std::size_t max_digits,
  bool (*is_digit)(char))
{
  std::size_t end = start;
  while(end < src.size() && end - start < max_digits && is_digit(src[end]))
    ++end;
  return end;
}

template <typename T>
std::basic_string<T> unescape_string_templ(const std::string &src)
{
  std::basic_string<T> dest;

  dest.reserve(src.size()); // about that long, but may be shorter

  for(std::size_t i = 0; i < src.size(); i++)
  {
    T ch = (unsigned char)src[i];

    if(ch == '\\') // escape?
    {
      // go to next character
      i++;
      INVARIANT(i < src.size(), "backslash can't be last character");

      ch = (unsigned char)src[i];
      switch(ch)
      {
      case '\\':
        dest.push_back(ch);
        break;
      case 'n': // NL (0x0a)
        dest.push_back('\n');
        break;
      case 't': // HT (0x09)
        dest.push_back('\t');
        break;
      case 'v': // VT (0x0b)
        dest.push_back('\v');
        break;
      case 'b': // BS (0x08)
        dest.push_back('\b');
        break;
      case 'r': // CR (0x0d)
        dest.push_back('\r');
        break;
      case 'f': // FF (0x0c)
        dest.push_back('\f');
        break;
      case 'a': // BEL (0x07)
        dest.push_back('\a');
        break;
      case '"':
        dest.push_back('"');
        break;
      case '\'':
        dest.push_back('\'');
        break;

      case 'u': // universal character
      case 'U': // universal character
      {
        // C11 6.4.3: exactly four or eight hexadecimal digits
        const std::size_t digits = (ch == 'u') ? 4 : 8;
        const std::size_t end = digits_end(src, i + 1, digits, is_hex_digit);
        if(end - (i + 1) != digits)
        {
          throw invalid_input_exceptiont{
            "incomplete universal character name " +
            src.substr(i - 1, end - (i - 1))};
        }

        append_universal_char(hex_to_unsigned(&src[i + 1], digits), dest);

        i = end - 1;
        break;
      }

      case 'x': // hex
      {
        // C11 6.4.4.4: all hexadecimal digits that follow, at least one
        const std::size_t end =
          digits_end(src, i + 1, src.size(), is_hex_digit);
        if(end == i + 1)
          throw invalid_input_exceptiont{
            "\\x used with no following hex digits"};

        // if T isn't sufficiently wide to hold unsigned values
        // the following might truncate; but then
        // universal characters in non-wide strings don't
        // really work; gcc just issues a warning.
        ch = hex_to_unsigned(&src[i + 1], end - (i + 1));
        dest.push_back(ch);

        i = end - 1;
        break;
      }

      default:
        if(is_octal_digit(src[i]))
        {
          // C11 6.4.4.4: one to three octal digits, so "\1234" is "S4"
          const std::size_t end = digits_end(src, i, 3, is_octal_digit);

          // as for hex, T may be too narrow for values above 0377
          ch = octal_to_unsigned(&src[i], end - i);
          dest.push_back(ch);

          i = end - 1;
        }
        else
        {
          // Unknown escape sequence.
          // Both GCC and CL turn \% into %, and GCC and Clang turn \8
          // into 8.
          dest.push_back(ch);
        }
      }
    }
    else
      dest.push_back(ch);
  }

  return dest;
}

std::string unescape_string(const std::string &src)
{
  return unescape_string_templ<char>(src);
}

std::basic_string<char32_t> unescape_wide_string(const std::string &src)
{
  return unescape_string_templ<char32_t>(src);
}

unsigned hex_to_unsigned(const char *hex, std::size_t digits)
{
  unsigned value = 0;

  for(; digits != 0; digits--, hex++)
  {
    char ch = *hex;

    if(ch == 0)
      break;

    value <<= 4;

    if(isdigit(ch))
      value |= ch - '0';
    else if(isxdigit(ch))
      value |= 10 + tolower(ch) - 'a';
  }

  return value;
}

unsigned octal_to_unsigned(const char *octal, std::size_t digits)
{
  unsigned value = 0;

  for(; digits != 0; digits--, octal++)
  {
    char ch = *octal;

    if(ch == 0)
      break;

    value <<= 3;

    if(isdigit(ch))
      value |= ch - '0';
  }

  return value;
}
