/*******************************************************************\

Module: ANSI-C Misc Utilities

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Misc Utilities

#ifndef CPROVER_ANSI_C_C_MISC_H
#define CPROVER_ANSI_C_C_MISC_H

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

#endif // CPROVER_ANSI_C_C_MISC_H
