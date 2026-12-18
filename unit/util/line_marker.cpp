/*******************************************************************\

Module: Unit tests of parse_line_marker

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of parse_line_marker

#include <util/line_marker.h>

#include <testing-utils/use_catch.h>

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
    REQUIRE(marker->file_name == "a\\b/c.c");

    marker = parse_line_marker("# 1 \"q\\\"uote/a.c\"");
    REQUIRE(marker->file_name == "q\"uote/a.c");

    // a backslash at the end of the line is dropped
    marker = parse_line_marker("# 3 \"d\\");
    REQUIRE(marker->file_name == "d");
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
