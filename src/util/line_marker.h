/*******************************************************************\

Module: Line Markers of C Preprocessors

Author: Kiro

\*******************************************************************/

/// \file
/// Line markers in the output of C preprocessors

#ifndef CPROVER_UTIL_LINE_MARKER_H
#define CPROVER_UTIL_LINE_MARKER_H

#include <optional>
#include <string>
#include <string_view>

/// A line marker: `# 12 "file" 1 3` (gcc, clang) or `#line 12 "file"`
/// (C17 6.10.4, as cl writes it).
struct line_markert
{
  /// the number of the line that follows the marker
  unsigned line_number;
  /// the file name, with escape sequences such as `\\`, `\"` and `\303`
  /// replaced by the characters they stand for (see unescape_string), if
  /// the marker has one; as written if it has an invalid escape sequence
  /// such as `\x` without hexadecimal digits
  std::optional<std::string> file_name;
};

/// Reads \p text, one line of a preprocessor's output, as a line marker:
/// blanks and tabs, `#`, blanks and tabs, optionally a word that starts
/// with `l` (`line`) followed by blanks and tabs, the line number and,
/// anywhere after it on the same line, the file name in double quotes. A
/// `\"` does not end the file name; a backslash at the end of the line is
/// dropped.
/// \return the marker, or an empty optional if \p text does not start
///   with `#` after blanks and tabs, or has no line number that fits in
///   an unsigned int
std::optional<line_markert> parse_line_marker(std::string_view text);

#endif // CPROVER_UTIL_LINE_MARKER_H
