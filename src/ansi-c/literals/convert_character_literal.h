/*******************************************************************\

Module: C++ Language Conversion

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// C++ Language Conversion

#ifndef CPROVER_ANSI_C_LITERALS_CONVERT_CHARACTER_LITERAL_H
#define CPROVER_ANSI_C_LITERALS_CONVERT_CHARACTER_LITERAL_H

#include <string>

#include <util/expr.h>

/// Convert the character literal \p src to an expression.
/// \param src: the literal as written, including its prefix and quotes
/// \param cpp: whether the literal is C++ rather than C, which decides
///   whether a literal with a single character and no prefix has type `int`
///   (C11 6.4.4.4p10) or `char` (C++11 [lex.ccon]/1), and which universal
///   character names are valid (see unescape_optionst)
/// \param source_location: the location of the literal
/// \return the value of the literal
exprt convert_character_literal(
  const std::string &src,
  bool cpp,
  const source_locationt &source_location);

#endif // CPROVER_ANSI_C_LITERALS_CONVERT_CHARACTER_LITERAL_H
