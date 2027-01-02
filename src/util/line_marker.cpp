/*******************************************************************\

Module: Line Markers of C Preprocessors

Author: Kiro

\*******************************************************************/

/// \file
/// Line markers in the output of C preprocessors

#include "line_marker.h"

#include "exception_utils.h"
#include "unescape_string.h"

#include <limits>

std::optional<line_markert> parse_line_marker(std::string_view text)
{
  std::size_t i = 0;
  const auto skip_blanks = [&]()
  {
    while(i < text.size() && (text[i] == ' ' || text[i] == '\t'))
      ++i;
  };

  skip_blanks();
  if(i >= text.size() || text[i] != '#')
    return {};
  ++i;
  skip_blanks();

  // "line", as in #line
  if(i < text.size() && text[i] == 'l')
  {
    while(i < text.size() && text[i] != ' ' && text[i] != '\t')
      ++i;
    skip_blanks();
  }

  if(i >= text.size() || text[i] < '0' || text[i] > '9')
    return {};
  unsigned long long line_number = 0;
  for(; i < text.size() && text[i] >= '0' && text[i] <= '9'; ++i)
  {
    line_number = line_number * 10 + static_cast<unsigned>(text[i] - '0');
    if(line_number > std::numeric_limits<unsigned>::max())
      return {};
  }

  line_markert result{static_cast<unsigned>(line_number), {}};

  while(i < text.size() && text[i] != '\n' && text[i] != '"')
    ++i;
  if(i >= text.size() || text[i] != '"')
    return result;
  ++i;

  // the file name, up to a double quote that is not escaped
  std::string escaped;
  for(; i < text.size() && text[i] != '\n' && text[i] != '"'; ++i)
  {
    if(text[i] == '\\')
    {
      // a backslash at the end of the line escapes nothing
      if(i + 1 >= text.size() || text[i + 1] == '\n')
        break;
      escaped += text[i++];
    }
    escaped += text[i];
  }
  try
  {
    result.file_name = unescape_string(escaped);
  }
  catch(const invalid_input_exceptiont &)
  {
    // gcc -E and clang -E do not write such a name, and both reject it
    // in #line. Keep the name as written, which likely is a path with
    // single backslashes, such as C:\xyz.
    result.file_name = escaped;
  }
  return result;
}
