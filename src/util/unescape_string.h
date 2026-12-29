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
/// for (C11 6.4.4.4, 6.4.3). An octal escape sequence has one to three
/// octal digits, so `\1234` is `\123` followed by `4`. A hexadecimal
/// escape sequence takes all hexadecimal digits that follow `\x`. A
/// universal character name, `\u` with four or `\U` with eight
/// hexadecimal digits, becomes its UTF-8 encoding. A backslash followed
/// by a character that starts no escape sequence becomes that character,
/// as gcc and cl turn `\%` into `%` and gcc and clang turn `\8` into `8`.
/// A value that does not fit in a char keeps its low-order bits.
/// \p src must not end with a backslash that escapes nothing.
/// \throws invalid_input_exceptiont if no hexadecimal digit follows a
///   `\x`, or fewer than four (eight) follow a `\u` (`\U`), which gcc
///   and clang reject
std::string unescape_string(const std::string &src);

/// As unescape_string, but each byte of \p src outside escape sequences
/// becomes one char32_t, a universal character name becomes its code
/// point, and an octal or hexadecimal escape sequence becomes a char32_t
/// with its value, keeping the low-order 32 bits.
/// \throws invalid_input_exceptiont as unescape_string does
std::basic_string<char32_t> unescape_wide_string(const std::string &src);

/// \return the value of the hexadecimal number in the first \p digits
///   characters of \p hex, or in fewer if \p hex ends earlier
unsigned hex_to_unsigned(const char *hex, std::size_t digits);

/// \return the value of the octal number in the first \p digits
///   characters of \p octal, or in fewer if \p octal ends earlier
unsigned octal_to_unsigned(const char *octal, std::size_t digits);

#endif // CPROVER_UTIL_UNESCAPE_STRING_H
