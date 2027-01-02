/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <fstream> // IWYU pragma: keep
#include <iostream>
#include <string>

bool has_prefix(const std::string &s, const std::string &prefix)
{
  return std::string(s, 0, prefix.size())==prefix;
}

/// \return True iff \p line ends in a backslash, which splices the next line
///   onto it.
static bool ends_with_backslash(const std::string &line)
{
  const std::size_t end = line.find_last_not_of("\r\n");
  return end != std::string::npos && line[end] == '\\';
}

/// \return True iff \p line holds nothing but a `//` comment that does not
///   continue on the next line.
static bool is_comment_only_line(const std::string &line)
{
  const std::size_t begin = line.find_first_not_of(" \t");
  return begin != std::string::npos && line.compare(begin, 2, "//") == 0 &&
         !ends_with_backslash(line);
}

/// Writes \p line as part of the string literal of the current library entry,
/// or starts a new entry. \p spliced tells whether the previous line ended in
/// a backslash, so that \p line continues it.
static void convert_line(const std::string &line, bool first, bool spliced)
{
  if(has_prefix(line, "/* FUNCTION: "))
  {
    if(!first)
      std::cout << "},\n";

    std::string function = std::string(line, 13, std::string::npos);
    std::size_t pos = function.find(' ');
    if(pos != std::string::npos)
      function = std::string(function, 0, pos);

    std::cout << "{ \"" << function << "\",\n";
    // source_locationt::built_in_library_entry recognises this file name
    std::cout << "  \"#line 1 \\\"<builtin-library-" << function
              << ">\\\"\\n\"\n";
  }
  else if(!first && !spliced && is_comment_only_line(line))
  {
    // All lines of a library entry form a single string literal, which
    // compilers limit in length (65536 bytes for clang with -Wpedantic, about
    // 64 KiB for Visual Studio). Comments need not be part of it; an empty
    // line keeps the line numbers of the code that follows.
    std::cout << "  \"\\n\"\n";
  }
  else if(!first)
  {
    std::cout << "  \"";

    for(unsigned i = 0; i < line.size(); i++)
    {
      const char ch = line[i];
      if(ch == '\\')
        std::cout << "\\\\";
      else if(ch == '"')
        std::cout << "\\\"";
      else if(ch == '\r' || ch == '\n')
      {
      }
      else
        std::cout << ch;
    }

    std::cout << "\\n\"\n";
  }
}

int main(int argc, char *argv[])
{
  std::string line;
  bool first = true;
  bool spliced = false;

  std::cout << "{\n";

  for(int i = 1; i < argc; ++i)
  {
    std::ifstream input_file(argv[i]);

    if(!input_file)
    {
      std::cerr << "Failed to open " << argv[i] << '\n';
      return 1;
    }

    while(getline(input_file, line))
    {
      convert_line(line, first, spliced);
      first = false;
      spliced = ends_with_backslash(line);
    }
  }

  if(!first)
    std::cout << "},\n";

  std::cout <<
    "{ 0, 0 }\n"
    "}";

  return 0;
}
