/*******************************************************************\

Module: Unit tests of preprocessor_line

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of preprocessor_line, which reads the line markers of a C
/// preprocessor's output. The `#` markers were recorded from gcc 13.3.0
/// and clang 18.1.3 (`-E`) on Linux. The `#line` forms are written by
/// hand in the syntax of the C standard (C17 6.10.4), which cl's `/E`
/// output also uses (not recorded here).

#include <util/message.h>

#include <ansi-c/ansi_c_parser.h>
#include <ansi-c/preprocessor_line.h>
#include <testing-utils/use_catch.h>

#include <string>

namespace
{
/// The file and line that a parser is left with after a line marker.
struct positiont
{
  std::string file;
  unsigned line;
};

positiont after(const std::string &marker)
{
  null_message_handlert message_handler;
  ansi_c_parsert parser{message_handler};
  parser.set_file("before.c");
  parser.set_line_no(99);
  // as the scanner passes it: the marker with its newline
  preprocessor_line((marker + "\n").c_str(), parser);
  return {id2string(parser.get_file()), parser.get_line_no()};
}
} // namespace

TEST_CASE("Line markers of gcc", "[core][ansi-c][preprocessor_line]")
{
  auto p = after("# 0 \"sp ace/a.c\"");
  REQUIRE(p.file == "sp ace/a.c");
  REQUIRE(p.line == 0);

  p = after("# 1 \"/usr/include/stdc-predef.h\" 1 3 4");
  REQUIRE(p.file == "/usr/include/stdc-predef.h");
  REQUIRE(p.line == 1);

  p = after("# 0 \"<command-line>\" 2");
  REQUIRE(p.file == "<command-line>");
  REQUIRE(p.line == 0);

  // gcc writes a backslash in a file name as two
  p = after("# 2 \"back\\\\slash/a.c\" 2");
  REQUIRE(p.file == "back\\slash/a.c");
  REQUIRE(p.line == 2);

  // and a double quote as \"
  p = after("# 1 \"q\\\"uote/a.c\"");
  REQUIRE(p.file == "q\"uote/a.c");
  REQUIRE(p.line == 1);
}

TEST_CASE("Line markers of clang", "[core][ansi-c][preprocessor_line]")
{
  auto p = after("# 389 \"<built-in>\" 3");
  REQUIRE(p.file == "<built-in>");
  REQUIRE(p.line == 389);

  p = after("# 1 \"<command line>\" 1");
  REQUIRE(p.file == "<command line>");
  REQUIRE(p.line == 1);

  p = after("# 1 \"back\\\\slash/inc.h\" 1");
  REQUIRE(p.file == "back\\slash/inc.h");
  REQUIRE(p.line == 1);
}

TEST_CASE("#line directives", "[core][ansi-c][preprocessor_line]")
{
  auto p = after("#line 7 \"x.c\"");
  REQUIRE(p.file == "x.c");
  REQUIRE(p.line == 7);

  // without a file name, the file stays
  p = after("#line 12");
  REQUIRE(p.file == "before.c");
  REQUIRE(p.line == 12);

  // blanks and tabs around # and line
  p = after("  #\tline  5 \"c:\\\\dir\\\\y.c\"");
  REQUIRE(p.file == "c:\\dir\\y.c");
  REQUIRE(p.line == 5);
}
