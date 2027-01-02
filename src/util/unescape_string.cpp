/*******************************************************************\

Module: Escape Sequences of C Literals

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Escape sequences of C string and character literals

#include "unescape_string.h"

#include "config.h"
#include "exception_utils.h"
#include "invariant.h"

#include <cctype>
#include <climits>
#include <cstdint>
#include <utility>

unescape_optionst unescape_optionst::from_config(bool cpp)
{
  using flavourt = configt::ansi_ct::flavourt;
  const flavourt mode = config.ansi_c.mode;

  unescape_optionst options;
  // Visual Studio's C compiler reads "\o{101}" as "o{101}"
  options.delimited_escapes = mode != flavourt::VISUAL_STUDIO;
  options.reject_out_of_range =
    mode == flavourt::CLANG || mode == flavourt::VISUAL_STUDIO;
  options.reject_beyond_unicode = options.reject_out_of_range;
  options.reject_universal_characters_below_a0 =
    mode == flavourt::CLANG && !cpp &&
    config.ansi_c.c_standard < configt::ansi_ct::c_standardt::C23;
  return options;
}

namespace
{
/// The value of the digits of an escape sequence
struct escape_valuet
{
  /// the low-order 32 bits of the value
  std::uint32_t low_bits = 0;
  /// whether the value needs more than 32 bits
  bool exceeds_32_bits = false;
};
} // namespace

/// \return the value of \p ch as a digit in base \p radix, 8 or 16, or
///   \p radix if \p ch is no such digit
static unsigned digit_value(char ch, unsigned radix)
{
  unsigned value;
  if(ch >= '0' && ch <= '9')
    value = static_cast<unsigned>(ch - '0');
  else if(ch >= 'a' && ch <= 'f')
    value = static_cast<unsigned>(ch - 'a') + 10;
  else if(ch >= 'A' && ch <= 'F')
    value = static_cast<unsigned>(ch - 'A') + 10;
  else
    return radix;
  return value < radix ? value : radix;
}

/// \return the end of the longest sequence of at most \p max_digits
///   characters of \p src from \p start on that are digits in base \p radix
static std::size_t digits_end(
  const std::string &src,
  std::size_t start,
  std::size_t max_digits,
  unsigned radix)
{
  std::size_t end = start;
  while(end < src.size() && end - start < max_digits &&
        digit_value(src[end], radix) < radix)
  {
    ++end;
  }
  return end;
}

/// \return the value of the digits in base \p radix from \p begin to \p end
///   in \p src
static escape_valuet digits_value(
  const std::string &src,
  std::size_t begin,
  std::size_t end,
  unsigned radix)
{
  escape_valuet result;
  for(std::size_t i = begin; i < end; ++i)
  {
    const std::uint64_t value =
      std::uint64_t{result.low_bits} * radix + digit_value(src[i], radix);
    // the value never decreases, so once it needs more than 32 bits, it
    // keeps needing them
    if(value > UINT32_MAX)
      result.exceeds_32_bits = true;
    result.low_bits = static_cast<std::uint32_t>(value);
  }
  return result;
}

/// Reads the digits of a delimited escape sequence such as `\x{41}`.
/// \param src: the text of a literal
/// \param [in,out] i: the index of the `{` in \p src, which follows a
///   backslash and a letter; on return, the index of the `}`
/// \param radix: 8 or 16
/// \return the value of the digits
/// \throws invalid_input_exceptiont, with gcc's messages, if there is no
///   digit or a character other than a digit comes before the `}`
static escape_valuet
delimited_escape_value(const std::string &src, std::size_t &i, unsigned radix)
{
  PRECONDITION(i >= 2 && src[i] == '{');

  const std::size_t end = digits_end(src, i + 1, src.size(), radix);
  if(end < src.size() && src[end] == '}')
  {
    if(end == i + 1)
      throw invalid_input_exceptiont{"empty delimited escape sequence"};

    const escape_valuet value = digits_value(src, i + 1, end, radix);
    i = end;
    return value;
  }

  throw invalid_input_exceptiont{
    "'\\" + std::string(1, src[i - 1]) + "{' not terminated with '}' after " +
    src.substr(i - 2, end - (i - 2))};
}

/// \return the code unit of an octal or hexadecimal escape sequence of
///   value \p value: its low-order \p unit_width bits
/// \throws invalid_input_exceptiont if \p value does not fit in
///   \p unit_width bits and \p options says to reject it
static std::uint32_t code_unit(
  const escape_valuet &value,
  std::size_t unit_width,
  const unescape_optionst &options,
  const std::string &kind)
{
  PRECONDITION(unit_width >= 1 && unit_width <= 32);

  const std::uint32_t mask =
    unit_width == 32 ? UINT32_MAX : (std::uint32_t{1} << unit_width) - 1;
  const bool fits = !value.exceeds_32_bits && (value.low_bits & ~mask) == 0;
  if(!fits && options.reject_out_of_range)
    throw invalid_input_exceptiont{kind + " escape sequence out of range"};

  return value.low_bits & mask;
}

/// \return the code point of a universal character name
/// \param value: the value of the digits of the universal character name
/// \param text: the universal character name as written
/// \param options: whether to reject code points above 0x10ffff and below
///   0xa0
/// \throws invalid_input_exceptiont, with gcc's message, for a surrogate
///   (0xd800 to 0xdfff) or a value above 0x7fffffff, or above 0x10ffff if
///   \p options says so; with clang's messages for a value below 0xa0 other
///   than `$`, `@` and `` ` `` if \p options says so
static std::uint32_t universal_character(
  const escape_valuet &value,
  const std::string &text,
  const unescape_optionst &options)
{
  // C11 6.4.3p2 rules out surrogates, C23 6.4.3p2 and C++11 [lex.charset]
  // also values above 0x10ffff. gcc accepts those up to 0x7fffffff with a
  // warning.
  const std::uint32_t code_point = value.low_bits;
  const bool surrogate = code_point >= 0xd800 && code_point <= 0xdfff;
  const bool beyond_unicode = code_point > 0x10ffff;
  if(
    value.exceeds_32_bits || surrogate || code_point > 0x7fffffff ||
    (beyond_unicode && options.reject_beyond_unicode))
  {
    throw invalid_input_exceptiont{
      text + " is not a valid universal character"};
  }

  // C11 6.4.3p2 also rules out those below 0xa0 other than $, @ and `,
  // which C23 and C++11 allow in literals
  if(
    options.reject_universal_characters_below_a0 && code_point < 0xa0 &&
    code_point != '$' && code_point != '@' && code_point != '`')
  {
    if(code_point < 0x20 || code_point >= 0x7f)
    {
      throw invalid_input_exceptiont{
        "universal character name refers to a control character"};
    }

    throw invalid_input_exceptiont{
      "character '" + std::string(1, static_cast<char>(code_point)) +
      "' cannot be specified by a universal character name"};
  }

  return code_point;
}

/// Appends the code units of \p code_point to \p dest: its UTF-8 encoding
/// if \p unit_width is less than 16, its UTF-16 encoding if it is less than
/// 32, and the code point itself otherwise. In UTF-8, code points above
/// 0x10ffff, which only gcc accepts, take up to six bytes, as in the
/// original definition of UTF-8 (RFC 2279) and as with gcc.
/// \throws invalid_input_exceptiont for a code point above 0x10ffff in
///   UTF-16, as gcc reports
template <typename T>
static void append_code_point(
  std::uint32_t code_point,
  std::size_t unit_width,
  std::basic_string<T> &dest)
{
  PRECONDITION(code_point <= 0x7fffffff);

  if(unit_width >= 32 || code_point < (unit_width >= 16 ? 0x10000u : 0x80u))
  {
    dest.push_back(static_cast<T>(code_point));
  }
  else if(unit_width >= 16)
  {
    if(code_point > 0x10ffff)
    {
      throw invalid_input_exceptiont{
        "converting UCN to execution character set: Invalid or incomplete "
        "multibyte or wide character"};
    }

    // a surrogate pair
    const std::uint32_t offset = code_point - 0x10000;
    dest.push_back(static_cast<T>(0xd800 + (offset >> 10)));
    dest.push_back(static_cast<T>(0xdc00 + (offset & 0x3ff)));
  }
  else
  {
    // the number of continuation bytes, each of which holds six bits; the
    // first byte holds 6 - continuation bits
    std::size_t continuation = 1;
    while(continuation < 5 && (code_point >> (5 * continuation + 6)) != 0)
      ++continuation;

    const std::uint32_t lead_marks = (0xffu << (7 - continuation)) & 0xffu;
    dest.push_back(
      static_cast<T>(lead_marks | (code_point >> (6 * continuation))));
    for(std::size_t k = continuation; k-- > 0;)
      dest.push_back(static_cast<T>(0x80 | ((code_point >> (6 * k)) & 0x3f)));
  }
}

/// Decodes the UTF-8 encoding (RFC 3629) of a character.
/// \param src: the text
/// \param i: the index of the first byte of the character in \p src
/// \return the number of bytes and the code point of the character, or a
///   number of 0 if the bytes from \p i on are no valid UTF-8 encoding: a
///   truncated or overlong one, or one of a surrogate or of a value above
///   0x10ffff
static std::pair<std::size_t, std::uint32_t>
utf8_character(const std::string &src, std::size_t i)
{
  const auto lead = static_cast<unsigned char>(src[i]);
  if(lead < 0x80)
    return {1, lead};

  std::size_t length;
  std::uint32_t code_point;
  std::uint32_t minimum;
  if(lead >= 0xc2 && lead <= 0xdf)
  {
    length = 2;
    code_point = lead & 0x1fu;
    minimum = 0x80;
  }
  else if(lead >= 0xe0 && lead <= 0xef)
  {
    length = 3;
    code_point = lead & 0x0fu;
    minimum = 0x800;
  }
  else if(lead >= 0xf0 && lead <= 0xf4)
  {
    length = 4;
    code_point = lead & 0x07u;
    minimum = 0x10000;
  }
  else
    return {0, 0};

  if(src.size() - i < length)
    return {0, 0};

  for(std::size_t k = 1; k < length; ++k)
  {
    const auto byte = static_cast<unsigned char>(src[i + k]);
    if((byte & 0xc0u) != 0x80u)
      return {0, 0};
    code_point = (code_point << 6) | (byte & 0x3fu);
  }

  if(
    code_point < minimum || code_point > 0x10ffff ||
    (code_point >= 0xd800 && code_point <= 0xdfff))
  {
    return {0, 0};
  }

  return {length, code_point};
}

/// Decodes the text of a literal (see unescape_wide_string).
/// \param src: the text
/// \param unit_width: the width of the code units
/// \param options: the choices where compilers differ
/// \param [out] character_starts: if not null, receives the index in the
///   result of the first code unit of each character, a source character or
///   an escape sequence
/// \return the code units
template <typename T>
std::basic_string<T> unescape_string_templ(
  const std::string &src,
  std::size_t unit_width,
  const unescape_optionst &options,
  std::vector<std::size_t> *character_starts = nullptr)
{
  PRECONDITION(unit_width <= sizeof(T) * CHAR_BIT);

  std::basic_string<T> dest;

  dest.reserve(src.size()); // about that long, but may be shorter

  for(std::size_t i = 0; i < src.size(); i++)
  {
    if(character_starts != nullptr)
      character_starts->push_back(dest.size());

    T ch = (unsigned char)src[i];

    if(ch == '\\') // escape?
    {
      const std::size_t start = i;

      // go to next character
      i++;
      INVARIANT(i < src.size(), "backslash can't be last character");

      // \x{41}, \o{101}, \u{41} and \N{LATIN CAPITAL LETTER A}
      const bool delimited =
        options.delimited_escapes && i + 1 < src.size() && src[i + 1] == '{';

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
        escape_valuet value;
        if(ch == 'u' && delimited)
        {
          ++i;
          value = delimited_escape_value(src, i, 16);
        }
        else
        {
          // C11 6.4.3: exactly four or eight hexadecimal digits
          const std::size_t digits = (ch == 'u') ? 4 : 8;
          const std::size_t end = digits_end(src, i + 1, digits, 16);
          if(end - (i + 1) != digits)
          {
            throw invalid_input_exceptiont{
              "incomplete universal character name " +
              src.substr(start, end - start)};
          }

          value = digits_value(src, i + 1, end, 16);
          i = end - 1;
        }

        append_code_point(
          universal_character(value, src.substr(start, i + 1 - start), options),
          unit_width,
          dest);
        break;
      }

      case 'x': // hex
      {
        escape_valuet value;
        if(delimited)
        {
          ++i;
          value = delimited_escape_value(src, i, 16);
        }
        else
        {
          // C11 6.4.4.4: all hexadecimal digits that follow, at least one
          const std::size_t end = digits_end(src, i + 1, src.size(), 16);
          if(end == i + 1)
            throw invalid_input_exceptiont{
              "\\x used with no following hex digits"};

          value = digits_value(src, i + 1, end, 16);
          i = end - 1;
        }

        dest.push_back(
          static_cast<T>(code_unit(value, unit_width, options, "hex")));
        break;
      }

      default:
        if(digit_value(src[i], 8) < 8)
        {
          // C11 6.4.4.4: one to three octal digits, so "\1234" is "S4"
          const std::size_t end = digits_end(src, i, 3, 8);
          dest.push_back(static_cast<T>(code_unit(
            digits_value(src, i, end, 8), unit_width, options, "octal")));

          i = end - 1;
        }
        else if((ch == 'o' || ch == 'N') && options.delimited_escapes)
        {
          // gcc's messages
          if(!delimited)
          {
            throw invalid_input_exceptiont{
              "'\\" + std::string(1, src[i]) + "' not followed by '{'"};
          }

          // \N{...} would need the names of all Unicode characters
          if(ch == 'N')
          {
            throw invalid_input_exceptiont{
              "named universal character escapes are not supported"};
          }

          ++i;
          dest.push_back(static_cast<T>(code_unit(
            delimited_escape_value(src, i, 8), unit_width, options, "octal")));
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
    else if(unit_width >= 16)
    {
      // A wide literal holds the code points of the source characters,
      // which gcc and clang read as UTF-8, in UTF-16 or UTF-32 (C11
      // 6.4.5p6); a narrow one holds the bytes of the source.
      const auto [length, code_point] = utf8_character(src, i);
      if(length == 0)
        throw invalid_input_exceptiont{"illegal character encoding"};

      append_code_point(code_point, unit_width, dest);
      i += length - 1;
    }
    else
    {
      // the bytes of the source; those of a UTF-8 sequence make one
      // character
      const std::size_t length = utf8_character(src, i).first;
      if(length == 0 && options.reject_invalid_utf8)
        throw invalid_input_exceptiont{"illegal character encoding"};

      dest.push_back(ch);
      for(std::size_t k = 1; k < length; ++k)
        dest.push_back(static_cast<unsigned char>(src[++i]));
    }
  }

  return dest;
}

std::string
unescape_string(const std::string &src, const unescape_optionst &options)
{
  return unescape_string_templ<char>(src, CHAR_BIT, options);
}

std::basic_string<char32_t> unescape_wide_string(
  const std::string &src,
  std::size_t unit_width,
  const unescape_optionst &options)
{
  return unescape_string_templ<char32_t>(src, unit_width, options);
}

std::vector<std::basic_string<char32_t>> unescape_characters(
  const std::string &src,
  std::size_t unit_width,
  const unescape_optionst &options)
{
  std::vector<std::size_t> starts;
  const std::basic_string<char32_t> units =
    unescape_string_templ<char32_t>(src, unit_width, options, &starts);

  std::vector<std::basic_string<char32_t>> characters;
  characters.reserve(starts.size());
  for(std::size_t k = 0; k < starts.size(); ++k)
  {
    const std::size_t end =
      k + 1 < starts.size() ? starts[k + 1] : units.size();
    characters.push_back(units.substr(starts[k], end - starts[k]));
  }
  return characters;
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
