/*******************************************************************\

Module: Diagnostics of C Preprocessors

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Diagnostics of C Preprocessors

#ifndef CPROVER_UTIL_PREPROCESSOR_DIAGNOSTICS_H
#define CPROVER_UTIL_PREPROCESSOR_DIAGNOSTICS_H

#include <iosfwd>

class messaget;

/// Reports each line that a preprocessor wrote to \p errors as a message
/// with a source location. Lines of the form `file:line: ...` (gcc,
/// clang) give the file and line; lines of the form
/// `file F line L column C function G: text` give all of these and
/// report only the text; other lines are reported without a location.
/// \param errors: the preprocessor's standard error
/// \param warning_only: report the lines as warnings rather than errors,
///   for a preprocessor that succeeded
/// \param message: where to report
void report_preprocessor_diagnostics(
  std::istream &errors,
  bool warning_only,
  messaget &message);

#endif // CPROVER_UTIL_PREPROCESSOR_DIAGNOSTICS_H
