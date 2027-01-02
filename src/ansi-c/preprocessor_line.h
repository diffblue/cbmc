/*******************************************************************\

Module: ANSI-C Language Conversion

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Language Conversion

#ifndef CPROVER_ANSI_C_PREPROCESSOR_LINE_H
#define CPROVER_ANSI_C_PREPROCESSOR_LINE_H

class parsert;

/// Sets the line number and, if given, the file of \p parser from the
/// line marker \p text (see parse_line_marker); does nothing if \p text
/// is not a line marker.
void preprocessor_line(
  const char *text,
  parsert &parser);

#endif // CPROVER_ANSI_C_PREPROCESSOR_LINE_H
