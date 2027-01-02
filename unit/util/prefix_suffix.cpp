/*******************************************************************\

Module: Unit tests for has_prefix and has_suffix

Author: Michael Tautschnig

\*******************************************************************/

#include <util/prefix.h>
#include <util/suffix.h>

#include <testing-utils/use_catch.h>

#include <string>
#include <string_view>

TEST_CASE("has_prefix", "[core][util][prefix_suffix]")
{
  const std::string_view s{"java::java.lang.Object"};

  REQUIRE(has_prefix(s, "java::"));
  REQUIRE(has_prefix(s, std::string_view{"java::java"}));
  REQUIRE(has_prefix(s, s));
  REQUIRE(has_prefix(s, ""));
  REQUIRE(has_prefix(std::string_view{}, ""));
  REQUIRE_FALSE(has_prefix(s, "jav::"));
  REQUIRE_FALSE(has_prefix(s, "Object"));
  REQUIRE_FALSE(has_prefix(std::string_view{}, "j"));
  REQUIRE_FALSE(has_prefix("java", "java::"));

  // std::string and C-string arguments keep working
  const std::string str{s};
  REQUIRE(has_prefix(str, "java::"));
  REQUIRE(has_prefix(str.c_str(), str));
}

TEST_CASE("has_suffix", "[core][util][prefix_suffix]")
{
  const std::string_view s{"java::java.lang.Object"};

  REQUIRE(has_suffix(s, "Object"));
  REQUIRE(has_suffix(s, std::string_view{".Object"}));
  REQUIRE(has_suffix(s, s));
  REQUIRE(has_suffix(s, ""));
  REQUIRE(has_suffix(std::string_view{}, ""));
  REQUIRE_FALSE(has_suffix(s, "Objec"));
  REQUIRE_FALSE(has_suffix(s, "java::"));
  REQUIRE_FALSE(has_suffix(std::string_view{}, "t"));
  REQUIRE_FALSE(has_suffix("Object", "lang.Object"));

  // std::string and C-string arguments keep working
  const std::string str{s};
  REQUIRE(has_suffix(str, "Object"));
  REQUIRE(has_suffix(str.c_str(), str));
}

TEST_CASE(
  "has_prefix and has_suffix honour the length of a non-NUL-terminated view",
  "[core][util][prefix_suffix]")
{
  const char buffer[] = {'a', 'b', 'c', 'd', 'e', 'f'};
  // "bcd", followed by 'e' rather than a NUL character
  const std::string_view middle{buffer + 1, 3};

  REQUIRE(has_prefix(middle, "bc"));
  REQUIRE(has_prefix(middle, "bcd"));
  REQUIRE_FALSE(has_prefix(middle, "bcde"));
  REQUIRE_FALSE(has_prefix(middle, "ab"));
  REQUIRE(has_prefix(std::string_view{"bcdxyz"}.substr(0, 3), middle));
  REQUIRE_FALSE(has_prefix(std::string_view{"bcxyz"}, middle));

  REQUIRE(has_suffix(middle, "cd"));
  REQUIRE(has_suffix(middle, "bcd"));
  REQUIRE_FALSE(has_suffix(middle, "cde"));
  REQUIRE_FALSE(has_suffix(middle, "abcd"));
  REQUIRE_FALSE(has_suffix(middle, "ef"));
  REQUIRE(has_suffix(std::string_view{"xyzbcd"}, middle));
  REQUIRE_FALSE(has_suffix(std::string_view{"xyzbcde"}, middle));
}
