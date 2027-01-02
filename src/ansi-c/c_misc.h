/*******************************************************************\

Module: ANSI-C Misc Utilities

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Misc Utilities

#ifndef CPROVER_ANSI_C_C_MISC_H
#define CPROVER_ANSI_C_C_MISC_H

#include <string>

/// Escape a sequence of bytes for use in a C string literal, as
/// \ref escape_string does.
/// \param in: the bytes of the string, without the terminating zero
/// \param escape_non_ascii: write all bytes beyond ASCII as escape sequences
/// \return the escaped string, to be enclosed in double quotes
std::string MetaString(const std::string &in, bool escape_non_ascii = false);

#endif // CPROVER_ANSI_C_C_MISC_H
