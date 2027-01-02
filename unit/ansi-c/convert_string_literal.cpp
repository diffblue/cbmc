/*******************************************************************\

Module: Unit tests of convert_string_literal

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of convert_string_literal for source characters that are no
/// valid UTF-8, which regression tests cannot check: their source files are
/// UTF-8.

#include <util/config.h>
#include <util/exception_utils.h>
#include <util/source_location.h>

#include <ansi-c/literals/convert_string_literal.h>
#include <testing-utils/use_catch.h>

#include <string>

/// \return the message of the invalid_source_file_exceptiont that
///   convert_string_literal throws for the C literals \p src, or "none"
static std::string conversion_error(const std::string &src)
{
  try
  {
    convert_string_literal(src, false, source_locationt{});
  }
  catch(const invalid_source_file_exceptiont &e)
  {
    return e.reason();
  }
  return "none";
}

TEST_CASE(
  "u8 string literals that are no valid UTF-8",
  "[core][ansi-c][convert_string_literal]")
{
  const configt::ansi_ct saved = config.ansi_c;

  SECTION("clang rejects them")
  {
    config.ansi_c.mode = configt::ansi_ct::flavourt::CLANG;
    REQUIRE(conversion_error("u8\"a\xe9\"") == "illegal character encoding");
    // the prefix applies to all parts of the concatenation
    REQUIRE(
      conversion_error("\"a\" u8\"\xc0\x80\"") == "illegal character encoding");
    REQUIRE(
      conversion_error("\"\xe9\" u8\"a\"") == "illegal character encoding");
    REQUIRE(
      conversion_error("u8\"\xed\xa0\x80\"") == "illegal character encoding");
    // escape sequences and ordinary string literals
    REQUIRE(conversion_error("u8\"\\xe9\xc3\xa9\"") == "none");
    REQUIRE(conversion_error("\"a\xe9\"") == "none");
  }

  SECTION("gcc keeps their bytes")
  {
    config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
    REQUIRE(conversion_error("u8\"a\xe9\"") == "none");
    REQUIRE(conversion_error("\"a\" u8\"\xc0\x80\"") == "none");
  }

  config.ansi_c = saved;
}
