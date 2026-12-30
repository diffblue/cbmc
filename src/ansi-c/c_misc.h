/*******************************************************************\

Module: ANSI-C Misc Utilities

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Misc Utilities

#ifndef CPROVER_ANSI_C_C_MISC_H
#define CPROVER_ANSI_C_C_MISC_H

#include <cstddef>
#include <string>

/// Escape a sequence of bytes for use in a C string literal.
/// Printable ASCII characters other than `"`, `\` and a `?` that follows
/// another `?` (which could start a trigraph) are written as they are. Unless
/// \p escape_non_ascii is set, so are well-formed UTF-8 sequences of
/// characters beyond ASCII that are neither control characters (U+0080 to
/// U+009F) nor noncharacters (such as U+FFFE). All other bytes are written as
/// escape sequences, using `\0` and three-digit octal escape sequences where C
/// has no other one. Where such an escape sequence is followed by a digit, the
/// result ends the string literal and starts a new one (`" "`), so that the
/// digit is not read as part of it.
/// \param in: the bytes of the string, without the terminating zero
/// \param escape_non_ascii: write all bytes beyond ASCII as escape sequences,
///   so that the result is ASCII and denotes the same bytes whatever the
///   source character set of a compiler that reads it. Otherwise, the result
///   is well-formed UTF-8 without control characters, which people can read.
/// \return the escaped string, to be enclosed in double quotes
std::string MetaString(const std::string &in, bool escape_non_ascii = false);

/// Escape the code units of a wide string for use in a C wide string literal,
/// as \ref MetaString does, but using hexadecimal rather than octal escape
/// sequences (except for `\0`). Unless \p escape_non_ascii is set, code units
/// that encode characters beyond ASCII that are neither control characters
/// nor noncharacters are written as the UTF-8 encoding of these characters.
/// Where a hexadecimal digit follows an escape sequence, the result ends the
/// string literal and starts a new one with the same prefix.
/// \param in: the code units of the string, without the terminating zero
/// \param prefix: the prefix of the string literal (`L`, `u` or `U`)
/// \param width: the width of a code unit in bits; code units of 16 bits
///   are read as UTF-16, others as UTF-32
/// \param escape_non_ascii: write all code units beyond ASCII as escape
///   sequences
/// \return the escaped string, to be enclosed in double quotes after the
///   prefix
std::string escape_wide_string(
  const std::basic_string<char32_t> &in,
  const std::string &prefix,
  std::size_t width,
  bool escape_non_ascii);

#endif // CPROVER_ANSI_C_C_MISC_H
