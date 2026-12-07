/*******************************************************************\

Module: Escape Sequences of C Literals

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Escape sequences of C string and character literals

#ifndef CPROVER_UTIL_UNESCAPE_STRING_H
#define CPROVER_UTIL_UNESCAPE_STRING_H

#include <string>

/// Replaces the escape sequences in \p src, the text of a C string or
/// character literal between its quotes, by the characters they stand
/// for. A universal character name (`\u`, `\U`) becomes its UTF-8
/// encoding. A backslash followed by a character that starts no escape
/// sequence becomes that character, as gcc and cl turn `\%` into `%`.
/// \p src must not end with a backslash that escapes nothing.
std::string unescape_string(const std::string &src);

/// As unescape_string, but each byte of \p src outside escape sequences
/// becomes one char32_t, and a universal character name becomes its code
/// point.
std::basic_string<char32_t> unescape_wide_string(const std::string &src);

/// \return the value of the hexadecimal number in the first \p digits
///   characters of \p hex, or in fewer if \p hex ends earlier
unsigned hex_to_unsigned(const char *hex, std::size_t digits);

/// \return the value of the octal number in the first \p digits
///   characters of \p octal, or in fewer if \p octal ends earlier
unsigned octal_to_unsigned(const char *octal, std::size_t digits);

#endif // CPROVER_UTIL_UNESCAPE_STRING_H
