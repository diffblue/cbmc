/*******************************************************************\

Module: Unit tests of unescape_string

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of unescape_string and unescape_wide_string

#include <util/exception_utils.h>
#include <util/unescape_string.h>

#include <testing-utils/use_catch.h>

#include <string>

/// \return the message of the invalid_input_exceptiont that unescape_string
///   throws for \p src with \p options, or "none"
static std::string
unescape_error(const std::string &src, const unescape_optionst &options = {})
{
  try
  {
    unescape_string(src, options);
  }
  catch(const invalid_input_exceptiont &e)
  {
    return e.reason();
  }
  return "none";
}

/// \return the message of the invalid_input_exceptiont that
///   unescape_wide_string throws for \p src, or "none"
static std::string wide_unescape_error(
  const std::string &src,
  std::size_t unit_width,
  const unescape_optionst &options)
{
  try
  {
    unescape_wide_string(src, unit_width, options);
  }
  catch(const invalid_input_exceptiont &e)
  {
    return e.reason();
  }
  return "none";
}

TEST_CASE("Universal character names", "[core][util][unescape_string]")
{
  unescape_optionst clang;
  clang.reject_beyond_unicode = true;

  SECTION("Surrogates")
  {
    REQUIRE(
      unescape_error("\\ud800") ==
      "\\ud800 is not a valid universal character");
    REQUIRE(
      unescape_error("\\U0000dfff") ==
      "\\U0000dfff is not a valid universal character");
    REQUIRE(
      wide_unescape_error("\\udbff", 32, {}) ==
      "\\udbff is not a valid universal character");
    REQUIRE(unescape_string("\\ud7ff\\ue000") == "\xed\x9f\xbf\xee\x80\x80");
  }

  SECTION("Code points above 0x10ffff")
  {
    // gcc: up to 0x7fffffff, encoded as in RFC 2279
    REQUIRE(unescape_string("\\U0010ffff") == "\xf4\x8f\xbf\xbf");
    REQUIRE(unescape_string("\\U00110000") == "\xf4\x90\x80\x80");
    REQUIRE(unescape_string("\\U00200000") == "\xf8\x88\x80\x80\x80");
    REQUIRE(unescape_string("\\U04000000") == "\xfc\x84\x80\x80\x80\x80");
    REQUIRE(unescape_string("\\U7fffffff") == "\xfd\xbf\xbf\xbf\xbf\xbf");
    REQUIRE(unescape_wide_string("\\U7fffffff") == U"\x7fffffff");
    REQUIRE(
      unescape_error("\\U80000000") ==
      "\\U80000000 is not a valid universal character");

    // clang
    REQUIRE(unescape_string("\\U0010ffff", clang) == "\xf4\x8f\xbf\xbf");
    REQUIRE(
      unescape_error("\\U00110000", clang) ==
      "\\U00110000 is not a valid universal character");
    REQUIRE(
      wide_unescape_error("\\U00110000", 32, clang) ==
      "\\U00110000 is not a valid universal character");
  }
}

TEST_CASE("Escape sequences out of range", "[core][util][unescape_string]")
{
  unescape_optionst clang;
  clang.reject_out_of_range = true;

  SECTION("gcc keeps the low-order bits")
  {
    REQUIRE(unescape_string("\\x141") == "A");
    REQUIRE(unescape_string("\\x1000000041") == "A");
    REQUIRE(unescape_string("\\501") == "A");
    REQUIRE(unescape_wide_string("\\x123456789", 32, {}) == U"\x23456789");
    REQUIRE(unescape_wide_string("\\x10041", 16, {}) == U"A");
    REQUIRE(unescape_wide_string("\\777", 8, {}) == U"\xff");
  }

  SECTION("clang rejects them")
  {
    REQUIRE(unescape_string("\\xff\\377", clang) == "\xff\xff");
    REQUIRE(
      unescape_error("\\x100", clang) == "hex escape sequence out of range");
    REQUIRE(
      unescape_error("\\x0100", clang) == "hex escape sequence out of range");
    REQUIRE(
      unescape_error("\\400", clang) == "octal escape sequence out of range");
    REQUIRE(
      wide_unescape_error("\\x10000", 16, clang) ==
      "hex escape sequence out of range");
    REQUIRE(unescape_wide_string("\\xffff", 16, clang) == U"\xffff");
    REQUIRE(
      wide_unescape_error("\\x100000000", 32, clang) ==
      "hex escape sequence out of range");
    REQUIRE(unescape_wide_string("\\xffffffff", 32, clang) == U"\xffffffff");
  }
}
