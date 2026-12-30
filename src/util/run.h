/*******************************************************************\

Module:

Author: Daniel Kroening

Date: August 2012

\*******************************************************************/


#ifndef CPROVER_UTIL_RUN_H
#define CPROVER_UTIL_RUN_H

#include <iosfwd>
#include <string>
#include <vector>

/// This performs shell quoting if necessary on input \p src.
std::string shell_quote(const std::string &src);

/// This runs the executable given by the file name \p what with the standard
/// input, output and error of this process, see the next function.
/// \return the exit status as described there
int run(const std::string &what, const std::vector<std::string> &argv);

/// This runs the executable given by the file name \p what.
/// Control returns when execution has finished.
/// Stdin, stdout and stderr may be redirected from/to a given file.
/// Give the empty string to retain the default handle.
/// Any shell-meta characters in the executable, \p argv and the I/O
/// redirect files are escaped as needed.
/// \return the exit status of the executable. If a signal terminated the
///   executable (not on Windows), 128 plus the number of the signal, as shells
///   report it, so that callers that check for a non-zero result treat this as
///   a failure; an executable that exits with status 128 plus N cannot be told
///   apart from one terminated by signal N. 1 (-1 on Windows) if the
///   executable cannot be run, or (not on Windows) a redirect file cannot be
///   opened.
int run(
  const std::string &what,
  const std::vector<std::string> &argv,
  const std::string &std_input,
  const std::string &std_output,
  const std::string &std_error);

/// This runs the executable given by the file name \p what.
/// Control returns when execution has finished.
/// Stdin and stderr may be redirected from/to a given file.
/// Give the empty string to retain the default handle.
/// Any output to stdout is stored in the \p std_output stream buffer.
/// Any shell-meta characters in the executable, \p argv and the I/O
/// redirect files are escaped as needed.
/// \return the exit status as described for the previous function, or -1 if
///   (not on Windows) the pipe for \p std_output cannot be created
int run(
  const std::string &what,
  const std::vector<std::string> &argv,
  const std::string &std_input,
  std::ostream &std_output,
  const std::string &std_error);

#ifdef _WIN32
/// This quotes Windows argument strings correctly
/// \p src is the string to be quoted
/// \return correctly quoted string
std::wstring quote_windows_arg(const std::wstring &src);
#endif

#endif // CPROVER_UTIL_RUN_H
