/*******************************************************************\

Module: Unit tests of unescape_string

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests of unescape_string and unescape_wide_string

#include <util/config.h>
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

TEST_CASE("Delimited escape sequences", "[core][util][unescape_string]")
{
  SECTION("gcc and clang")
  {
    REQUIRE(unescape_string("\\x{41}B") == "AB");
    REQUIRE(unescape_string("\\x{0000000041}") == "A");
    REQUIRE(unescape_string("\\o{101}2") == "A2");
    REQUIRE(unescape_string("\\u{e9}") == "\xc3\xa9");
    REQUIRE(unescape_wide_string("\\u{1F600}") == U"\U0001F600");
    REQUIRE(unescape_wide_string("\\x{41}g") == U"Ag");

    REQUIRE(unescape_error("\\x{}") == "empty delimited escape sequence");
    REQUIRE(unescape_error("\\u{}") == "empty delimited escape sequence");
    REQUIRE(
      unescape_error("\\x{4g}") ==
      "'\\x{' not terminated with '}' after \\x{4");
    REQUIRE(
      unescape_error("\\u{e9") ==
      "'\\u{' not terminated with '}' after \\u{e9");
    REQUIRE(
      unescape_error("\\o{18}") ==
      "'\\o{' not terminated with '}' after \\o{1");
    REQUIRE(unescape_error("\\o101") == "'\\o' not followed by '{'");
    REQUIRE(unescape_error("\\N") == "'\\N' not followed by '{'");
    REQUIRE(
      unescape_error("\\N{LATIN SMALL LETTER A}") ==
      "named universal character escapes are not supported");
    REQUIRE(
      unescape_error("\\U{e9}") == "incomplete universal character name \\U");
  }

  SECTION("Visual Studio's C compiler")
  {
    unescape_optionst options;
    options.delimited_escapes = false;
    REQUIRE(unescape_string("\\o{101}", options) == "o{101}");
    REQUIRE(unescape_string("\\N{x}", options) == "N{x}");
    REQUIRE(
      unescape_error("\\x{41}", options) ==
      "\\x used with no following hex digits");
  }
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
    REQUIRE(
      wide_unescape_error("\\u{dbff}", 32, {}) ==
      "\\u{dbff} is not a valid universal character");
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
    REQUIRE(
      unescape_error("\\u{1000000e9}") ==
      "\\u{1000000e9} is not a valid universal character");

    // clang
    REQUIRE(unescape_string("\\U0010ffff", clang) == "\xf4\x8f\xbf\xbf");
    REQUIRE(
      unescape_error("\\U00110000", clang) ==
      "\\U00110000 is not a valid universal character");
    REQUIRE(
      wide_unescape_error("\\U00110000", 32, clang) ==
      "\\U00110000 is not a valid universal character");
    REQUIRE(
      wide_unescape_error("\\u{110000}", 32, clang) ==
      "\\u{110000} is not a valid universal character");
  }

  SECTION("Code points below 0xa0")
  {
    // gcc, and clang in C23 and C++11
    REQUIRE(unescape_string("\\u0041\\U0000009f") == "A\xc2\x9f");
    REQUIRE(
      unescape_wide_string("\\u0000\\u{7f}") == std::u32string(U"\0\x7f", 2));

    // clang in C before C23 (C11 6.4.3p2)
    unescape_optionst c11;
    c11.reject_universal_characters_below_a0 = true;
    REQUIRE(
      unescape_string("\\u0024\\u0040\\u0060\\u00a0", c11) == "$@`\xc2\xa0");
    REQUIRE(
      unescape_error("\\u0041", c11) ==
      "character 'A' cannot be specified by a universal character name");
    REQUIRE(
      unescape_error("\\u{20}", c11) ==
      "character ' ' cannot be specified by a universal character name");
    REQUIRE(
      unescape_error("\\u0000", c11) ==
      "universal character name refers to a control character");
    REQUIRE(
      unescape_error("\\U0000007f", c11) ==
      "universal character name refers to a control character");
    REQUIRE(
      wide_unescape_error("\\u009f", 32, c11) ==
      "universal character name refers to a control character");
  }

  SECTION("Options of the language flavours and standards")
  {
    const configt::ansi_ct saved = config.ansi_c;
    const auto below_a0 = [](bool cpp)
    {
      return unescape_optionst::from_config(cpp)
        .reject_universal_characters_below_a0;
    };

    config.ansi_c.mode = configt::ansi_ct::flavourt::CLANG;
    config.ansi_c.c_standard = configt::ansi_ct::c_standardt::C17;
    REQUIRE(below_a0(false));
    REQUIRE(!below_a0(true));
    config.ansi_c.c_standard = configt::ansi_ct::c_standardt::C23;
    REQUIRE(!below_a0(false));
    config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
    config.ansi_c.c_standard = configt::ansi_ct::c_standardt::C11;
    REQUIRE(!below_a0(false));

    config.ansi_c = saved;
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
    REQUIRE(unescape_string("\\x{1000000041}") == "A");
    REQUIRE(unescape_string("\\501") == "A");
    REQUIRE(unescape_string("\\o{40000000101}") == "A");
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
      unescape_error("\\x{0100}", clang) == "hex escape sequence out of range");
    REQUIRE(
      unescape_error("\\400", clang) == "octal escape sequence out of range");
    REQUIRE(
      wide_unescape_error("\\x10000", 16, clang) ==
      "hex escape sequence out of range");
    REQUIRE(unescape_wide_string("\\xffff", 16, clang) == U"\xffff");
    REQUIRE(
      wide_unescape_error("\\x100000000", 32, clang) ==
      "hex escape sequence out of range");
    REQUIRE(
      wide_unescape_error("\\x{100000000}", 32, clang) ==
      "hex escape sequence out of range");
    REQUIRE(unescape_wide_string("\\xffffffff", 32, clang) == U"\xffffffff");
    REQUIRE(
      unescape_wide_string("\\o{37777777777}", 32, clang) == U"\xffffffff");
  }
}

TEST_CASE(
  "Source characters and encodings of wide literals",
  "[core][util][unescape_string]")
{
  SECTION("UTF-8 source characters")
  {
    REQUIRE(unescape_wide_string("a\xc3\xa9", 32, {}) == U"a\u00e9");
    REQUIRE(unescape_wide_string("\xe2\x82\xac", 16, {}) == U"\u20ac");
    REQUIRE(unescape_wide_string("\xf0\x9f\x98\x80", 32, {}) == U"\U0001F600");
    // narrow literals keep the bytes of the source, valid UTF-8 or not
    REQUIRE(unescape_string("\xc3\xa9\xff") == "\xc3\xa9\xff");
    REQUIRE(unescape_wide_string("\xc3\xa9", 8, {}) == U"\xc3\xa9");
  }

  SECTION("UTF-16")
  {
    REQUIRE(
      unescape_wide_string("\xf0\x9f\x98\x80", 16, {}) == U"\xd83d\xde00");
    REQUIRE(unescape_wide_string("\\U0001F600", 16, {}) == U"\xd83d\xde00");
    REQUIRE(unescape_wide_string("\\U0010FFFF", 16, {}) == U"\xdbff\xdfff");
    REQUIRE(unescape_wide_string("\\uffff", 16, {}) == U"\xffff");
    // gcc accepts this universal character name, but not in UTF-16
    REQUIRE(
      wide_unescape_error("\\U00110000", 16, {}) ==
      "converting UCN to execution character set: Invalid or incomplete "
      "multibyte or wide character");
    REQUIRE(unescape_wide_string("\\U00110000", 32, {}) == U"\x110000");
  }

  SECTION("Invalid UTF-8")
  {
    const std::string invalid[] = {
      "\xe9",             // a lead byte alone
      "\x80",             // a continuation byte alone
      "\xc0\x80",         // overlong
      "\xe0\x80\x80",     // overlong
      "\xed\xa0\x80",     // a surrogate
      "\xf4\x90\x80\x80", // above 0x10ffff
      "\xe2\x82",         // truncated
      "\xf8\x88\x80\x80\x80"};
    // clang's rules for u8 string literals
    unescape_optionst utf8_literal;
    utf8_literal.reject_invalid_utf8 = true;
    for(const auto &text : invalid)
    {
      REQUIRE(
        wide_unescape_error(text, 32, {}) == "illegal character encoding");
      REQUIRE(
        wide_unescape_error(text, 16, {}) == "illegal character encoding");
      REQUIRE(
        unescape_error("a" + text, utf8_literal) ==
        "illegal character encoding");
      // gcc's rules, and ordinary string literals
      REQUIRE(unescape_string("a" + text) == "a" + text);
    }
    // escape sequences are code units, not source characters
    REQUIRE(
      unescape_string("\\xe9\\377\xc3\xa9", utf8_literal) ==
      "\xe9\xff\xc3\xa9");
  }
}

TEST_CASE("Characters of literals", "[core][util][unescape_string]")
{
  using characterst = std::vector<std::basic_string<char32_t>>;

  SECTION("UTF-8 code units")
  {
    // the bytes of a UTF-8 sequence make one character, invalid ones one each
    REQUIRE(
      unescape_characters("a\xc3\xa9\\x41\\u00e9\xff", 8, {}) ==
      characterst{U"a", U"\xc3\xa9", U"A", U"\xc3\xa9", U"\xff"});
  }

  SECTION("UTF-16 and UTF-32 code units")
  {
    REQUIRE(
      unescape_characters("a\xf0\x9f\x98\x80\\xd83d", 16, {}) ==
      characterst{U"a", U"\xd83d\xde00", U"\xd83d"});
    REQUIRE(
      unescape_characters("a\xf0\x9f\x98\x80", 32, {}) ==
      characterst{U"a", U"\U0001F600"});
  }
}
