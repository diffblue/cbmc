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

// Ugh. Characters have type 'int' in C, but type
// 'char' in C++.

/// Convert the character literal \p src to an expression.
/// \param src: the literal as written, including its prefix and quotes
/// \param force_integer_type: give a literal with a single character and no
///   prefix type `int` rather than `char`
/// \param cpp: whether the literal is C++ rather than C, which decides which
///   universal character names are valid (see unescape_optionst)
/// \param source_location: the location of the literal
/// \return the value of the literal
exprt convert_character_literal(
  const std::string &src,
  bool force_integer_type,
  bool cpp,
  const source_locationt &source_location);

#endif // CPROVER_ANSI_C_LITERALS_CONVERT_CHARACTER_LITERAL_H
