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

/// Reports each line that a preprocessor wrote to \p errors as one
/// message. A line of the form `file:line: ...` (gcc, clang) is reported
/// in full, with that file and line as source location. A line of the
/// form `file F line L column C function G: text` is reported as `text`,
/// with F, L, C and G as source location. Any other line, such as
/// `In file included from ...`, is reported in full without a source
/// location.
/// \param errors: the preprocessor's standard error
/// \param warning_only: report the lines as warnings rather than errors,
///   for a preprocessor that succeeded
/// \param message: where to report
void report_preprocessor_diagnostics(
  std::istream &errors,
  bool warning_only,
  messaget &message);

#endif // CPROVER_UTIL_PREPROCESSOR_DIAGNOSTICS_H
