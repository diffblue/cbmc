/*******************************************************************\

Module: Unit tests of parse_line_marker

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of parse_line_marker

#include <util/line_marker.h>

#include <testing-utils/use_catch.h>

#include <limits>
#include <string>

TEST_CASE("Line markers", "[core][util][line_marker]")
{
  SECTION("gcc and clang")
  {
    const auto marker = parse_line_marker("# 1 \"/usr/include/x.h\" 1 3 4");
    REQUIRE(marker.has_value());
    REQUIRE(marker->line_number == 1);
    REQUIRE(marker->file_name == "/usr/include/x.h");
  }

  SECTION("#line, with and without a file name")
  {
    auto marker = parse_line_marker("  #\tline 12 \"x.c\"\n");
    REQUIRE(marker.has_value());
    REQUIRE(marker->line_number == 12);
    REQUIRE(marker->file_name == "x.c");

    marker = parse_line_marker("#line 7");
    REQUIRE(marker.has_value());
    REQUIRE(marker->line_number == 7);
    REQUIRE_FALSE(marker->file_name.has_value());
  }

  SECTION("escape sequences in the file name")
  {
    // as gcc and clang write a\b and q"uote
    auto marker = parse_line_marker("# 2 \"a\\\\b/c.c\" 2");
    REQUIRE(marker.has_value());
    REQUIRE(marker->file_name == "a\\b/c.c");

    marker = parse_line_marker("# 1 \"q\\\"uote/a.c\"");
    REQUIRE(marker.has_value());
    REQUIRE(marker->file_name == "q\"uote/a.c");

    // a backslash at the end of the line is dropped, before the newline
    // that the scanner passes, too
    marker = parse_line_marker("# 3 \"d\\");
    REQUIRE(marker.has_value());
    REQUIRE(marker->file_name == "d");

    marker = parse_line_marker("# 3 \"d\\\n");
    REQUIRE(marker.has_value());
    REQUIRE(marker->file_name == "d");
  }

  SECTION("octal escape sequences in the file name")
  {
    // clang -E writes each byte of the UTF-8 encoding of U+00E9, the e
    // with acute accent, in the directory name "dir <U+00E9>1" as three
    // octal digits; the 1 that follows is not part of the escape sequence
    const auto marker = parse_line_marker("# 1 \"./dir \\303\\2511/h1.h\" 1");
    REQUIRE(marker.has_value());
    const std::string e_acute = "\xc3\xa9";
    REQUIRE(marker->file_name == "./dir " + e_acute + "1/h1.h");
  }

  SECTION("invalid escape sequences in the file name")
  {
    // gcc and clang reject \x without hexadecimal digits in #line; the
    // file name is kept as written
    const auto marker = parse_line_marker("#line 1 \"C:\\xyz\\n.h\"");
    REQUIRE(marker.has_value());
    REQUIRE(marker->line_number == 1);
    REQUIRE(marker->file_name == "C:\\xyz\\n.h");
  }

  SECTION("line numbers up to the largest unsigned int")
  {
    const unsigned max = std::numeric_limits<unsigned>::max();
    const auto marker =
      parse_line_marker("# " + std::to_string(max) + " \"x.c\"");
    REQUIRE(marker.has_value());
    REQUIRE(marker->line_number == max);

    REQUIRE_FALSE(
      parse_line_marker("# " + std::to_string(max + 1ull) + " \"x.c\"")
        .has_value());
  }

  SECTION("not line markers")
  {
    REQUIRE_FALSE(parse_line_marker("").has_value());
    REQUIRE_FALSE(parse_line_marker("int x; # 1").has_value());
    REQUIRE_FALSE(parse_line_marker("#pragma omp parallel").has_value());
    REQUIRE_FALSE(parse_line_marker("#ident \"x\"").has_value());
    REQUIRE_FALSE(parse_line_marker("# \"x.c\"").has_value());
    REQUIRE_FALSE(parse_line_marker("# 99999999999 \"x.c\"").has_value());
  }
}
