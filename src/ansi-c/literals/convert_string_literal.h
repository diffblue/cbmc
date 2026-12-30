/*******************************************************************\

Module: C/C++ Language Conversion

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// C/C++ Language Conversion

#ifndef CPROVER_ANSI_C_LITERALS_CONVERT_STRING_LITERAL_H
#define CPROVER_ANSI_C_LITERALS_CONVERT_STRING_LITERAL_H

#include <string>

#include <util/expr.h>

/// Converts a string literal, or several that are to be concatenated.
/// \param src: the literals as written, with their prefixes and quotes,
///   possibly separated by white space
/// \param cpp: whether the literals are C++ rather than C, which decides
///   which universal character names are valid (see unescape_optionst)
/// \param source_location: where the literals start
/// \return a string_constantt, whose elements are unsigned char rather than
///   char for a u8 literal in C23, or, if a literal has the prefix L, u or
///   U, which then applies to all of them, an array
/// \throws invalid_source_file_exceptiont at \p source_location if a
///   literal has an invalid escape sequence or source character (see
///   unescape_string and unescape_wide_string), or if literals have
///   different prefixes
exprt convert_string_literal(
  const std::string &src,
  bool cpp,
  const source_locationt &source_location);

#endif // CPROVER_ANSI_C_LITERALS_CONVERT_STRING_LITERAL_H
