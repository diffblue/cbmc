/*******************************************************************\

Module: Unit tests for expr-to-java string conversion

Author: Diffblue Ltd.

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/namespace.h>
#include <util/string_constant.h>
#include <util/symbol_table.h>

#include <java_bytecode/expr2java.h>
#include <java_bytecode/java_string_literal_expr.h>
#include <java_bytecode/java_types.h>
#include <testing-utils/use_catch.h>

#include <optional>

TEST_CASE(
  "expr2java tests",
  "[core][java_bytecode][expr2java][floating_point_to_java_string]")
{
  SECTION("0.0 double to string")
  {
    REQUIRE(floating_point_to_java_string(0.0) == "0.0");
  }

  SECTION("0.0 float to string")
  {
    REQUIRE(floating_point_to_java_string(0.0f) == "0.0f");
  }

  SECTION("-0.0 double to string")
  {
    REQUIRE(floating_point_to_java_string(-0.0) == "-0.0");
  }

  SECTION("-0.0 float to string")
  {
    REQUIRE(floating_point_to_java_string(-0.0f) == "-0.0f");
  }

  SECTION("1.0 double to string")
  {
    REQUIRE(floating_point_to_java_string(1.0) == "1.0");
  }

  SECTION("1.0 float to string")
  {
    REQUIRE(floating_point_to_java_string(1.0f) == "1.0f");
  }

  SECTION("-1.0 double to string")
  {
    REQUIRE(floating_point_to_java_string(-1.0) == "-1.0");
  }

  SECTION("-1.0 float to string")
  {
    REQUIRE(floating_point_to_java_string(-1.0f) == "-1.0f");
  }

  SECTION("Infinity double to string")
  {
    REQUIRE(
      floating_point_to_java_string(static_cast<double>(INFINITY)) ==
      "Double.POSITIVE_INFINITY");
  }

  SECTION("Infinity float to string")
  {
    REQUIRE(
      floating_point_to_java_string(static_cast<float>(INFINITY)) ==
      "Float.POSITIVE_INFINITY");
  }

  SECTION("Negative infinity double to string")
  {
    REQUIRE(
      floating_point_to_java_string(static_cast<double>(-INFINITY)) ==
      "Double.NEGATIVE_INFINITY");
  }

  SECTION("Negative infinity float to string")
  {
    REQUIRE(
      floating_point_to_java_string(static_cast<float>(-INFINITY)) ==
      "Float.NEGATIVE_INFINITY");
  }

  SECTION("Float NaN to string")
  {
    REQUIRE(
      floating_point_to_java_string(static_cast<float>(NAN)) == "Float.NaN");
  }

  SECTION("Double NaN to string")
  {
    REQUIRE(
      floating_point_to_java_string(static_cast<double>(NAN)) == "Double.NaN");
  }

  SECTION("Hex float to string (print a comment)")
  {
    const float value = std::strtof("0x1p+37f", nullptr);
#ifndef _MSC_VER
    REQUIRE(
      floating_point_to_java_string(value) == "0x1p+37f /* 1.37439e+11 */");
#elif _MSC_VER >= 1928
    REQUIRE(
      floating_point_to_java_string(value) ==
      "0x1.0000000000000p+37f /* 1.37439e+11 */");
#else
    REQUIRE(
      floating_point_to_java_string(value) ==
      "0x1.000000p+37f /* 1.37439e+11 */");
#endif
  }

  SECTION("Hex double to string (print a comment)")
  {
    const double value = std::strtod("0x1p+37f", nullptr);
#ifndef _MSC_VER
    REQUIRE(
      floating_point_to_java_string(value) == "0x1p+37 /* 1.37439e+11 */");
#elif _MSC_VER >= 1928
    REQUIRE(
      floating_point_to_java_string(value) ==
      "0x1.0000000000000p+37 /* 1.37439e+11 */");
#else
    REQUIRE(
      floating_point_to_java_string(value) ==
      "0x1.000000p+37 /* 1.37439e+11 */");
#endif
  }

  SECTION("Beyond numeric limits")
  {
#ifndef _MSC_VER
    REQUIRE(
      floating_point_to_java_string(-5.56268e-309)
        .find("/* -5.56268e-309 */") != std::string::npos);
#else
    REQUIRE(floating_point_to_java_string(-5.56268e-309) == "-5.56268e-309");
#endif
  }

  SECTION("Precise exponent")
  {
    REQUIRE(floating_point_to_java_string(3e+06) == "3e+06");
    REQUIRE(floating_point_to_java_string(3e+06f) == "3e+06f");
  }
}

/// Read a Java string or character literal as the Java compiler does: first
/// translate Unicode escapes (JLS 3.3), then read the escape sequences of the
/// literal (JLS 3.10.4, 3.10.5 and 3.10.7).
/// \param src: the literal, including its quotes
/// \param quote: `"` for a string literal, `'` for a character literal
/// \return the UTF-16 code units that the literal denotes, or an empty optional
///   if \p src is not one such literal that consists of printable US-ASCII
///   characters
static std::optional<std::u16string>
read_java_literal(const std::string &src, const char quote)
{
  std::u16string units;
  // A backslash begins a Unicode escape if an even number of backslashes
  // precede it.
  std::size_t preceding_backslashes = 0;
  for(std::size_t i = 0; i < src.size();)
  {
    if(src[i] < ' ' || src[i] > '~')
      return {};
    if(
      src[i] == '\\' && preceding_backslashes % 2 == 0 && i + 1 < src.size() &&
      src[i + 1] == 'u')
    {
      std::size_t j = i + 1;
      while(j < src.size() && src[j] == 'u')
        ++j;
      const std::string hex = src.substr(j, 4);
      if(
        hex.size() != 4 ||
        hex.find_first_not_of("0123456789abcdefABCDEF") != std::string::npos)
      {
        return {};
      }
      units += static_cast<char16_t>(std::stoul(hex, nullptr, 16));
      preceding_backslashes = 0;
      i = j + 4;
      continue;
    }
    preceding_backslashes = src[i] == '\\' ? preceding_backslashes + 1 : 0;
    units += static_cast<char16_t>(src[i]);
    ++i;
  }

  if(units.size() < 2 || units.front() != quote || units.back() != quote)
    return {};
  const std::size_t end = units.size() - 1;
  std::u16string result;
  for(std::size_t i = 1; i < end; ++i)
  {
    const char16_t unit = units[i];
    // Line terminators and unescaped quotes end the literal early.
    if(unit == u'\n' || unit == u'\r' || unit == quote)
      return {};
    if(unit != u'\\')
    {
      result += unit;
      continue;
    }
    ++i;
    if(i == end)
      return {};
    switch(units[i])
    {
    case u'b':
      result += u'\b';
      break;
    case u's':
      result += u' ';
      break;
    case u't':
      result += u'\t';
      break;
    case u'n':
      result += u'\n';
      break;
    case u'f':
      result += u'\f';
      break;
    case u'r':
      result += u'\r';
      break;
    case u'"':
    case u'\'':
    case u'\\':
      result += units[i];
      break;
    default:
    {
      if(units[i] < u'0' || units[i] > u'7')
        return {};
      // Octal escapes have at most three digits, the first of which is at most
      // 3 if there are three.
      const std::size_t max_digits = units[i] <= u'3' ? 3 : 2;
      char16_t value = static_cast<char16_t>(units[i] - u'0');
      for(std::size_t digits = 1; digits < max_digits && i + 1 < end &&
                                  units[i + 1] >= u'0' && units[i + 1] <= u'7';
          ++digits)
      {
        ++i;
        value = static_cast<char16_t>(value * 8 + (units[i] - u'0'));
      }
      result += value;
    }
    }
  }
  return result;
}

/// \param unit: a UTF-16 code unit
/// \return \p unit encoded as in CONSTANT_Utf8 entries of class files (JVMS
///   4.4.7): U+0000 and the code units from 0x80 to 0x7ff take two bytes,
///   the code units from 0x800 (including surrogates) take three bytes.
static std::string modified_utf8(const char16_t unit)
{
  if(unit >= 0x01 && unit <= 0x7f)
    return std::string{static_cast<char>(unit)};
  if(unit <= 0x7ff)
  {
    return std::string{
      static_cast<char>(0xc0 | (unit >> 6)),
      static_cast<char>(0x80 | (unit & 0x3f))};
  }
  return std::string{
    static_cast<char>(0xe0 | (unit >> 12)),
    static_cast<char>(0x80 | ((unit >> 6) & 0x3f)),
    static_cast<char>(0x80 | (unit & 0x3f))};
}

TEST_CASE(
  "expr2java writes Java string literals",
  "[core][java_bytecode][expr2java]")
{
  symbol_tablet symbol_table;
  const namespacet ns{symbol_table};
  const auto literal = [&ns](const std::string &value)
  { return expr2java(java_string_literal_exprt{value}, ns); };

  SECTION("Printable ASCII characters other than quote and backslash")
  {
    REQUIRE(literal("a ?? ~'") == R"("a ?? ~'")");
  }

  SECTION("Characters that have escape sequences")
  {
    REQUIRE(literal("\b\t\n\f\r\"\\") == R"("\b\t\n\f\r\"\\")");
  }

  SECTION("Other control characters")
  {
    // Modified UTF-8 encodes U+0000 as 0xc0 0x80; U+0085 is 0xc2 0x85.
    REQUIRE(
      literal("\xc0\x80"
              "1\x01\x07\x0b\x1b\x7f\xc2\x85") ==
      R"("\u00001\u0001\u0007\u000b\u001b\u007f\u0085")");
  }

  SECTION("Characters beyond ASCII")
  {
    // U+00E9, U+20AC, U+FFFF
    REQUIRE(
      literal("\xc3\xa9\xe2\x82\xac\xef\xbf\xbf") == R"("\u00e9\u20ac\uffff")");
  }

  SECTION("Characters beyond the Basic Multilingual Plane")
  {
    // U+1F600 in modified UTF-8, which encodes each surrogate separately, and
    // in UTF-8
    REQUIRE(literal("\xed\xa0\xbd\xed\xb8\x80") == R"("\ud83d\ude00")");
    REQUIRE(literal("\xf0\x9f\x98\x80") == R"("\ud83d\ude00")");
  }

  SECTION("Unpaired surrogates")
  {
    REQUIRE(
      literal("\xed\xa0\x80"
              "a\xed\xb0\x80") == R"("\ud800a\udc00")");
  }

  SECTION("String constants")
  {
    REQUIRE(
      expr2java(string_constantt{"\x07\xc3\xa9\"\\"}, ns) ==
      R"("\u0007\u00e9\"\\")");
  }

  SECTION("Every UTF-16 code unit reads back as the same code unit")
  {
    // The digits and the u that follow the code unit would extend an octal or
    // a Unicode escape that the code unit is written as.
    for(char32_t unit = 0; unit <= 0xffff; ++unit)
    {
      INFO("code unit " << static_cast<unsigned>(unit));
      const std::string java =
        literal(modified_utf8(static_cast<char16_t>(unit)) + "07u0041");
      const auto read_back = read_java_literal(java, '"');
      REQUIRE(read_back.has_value());
      REQUIRE(
        *read_back == static_cast<char16_t>(unit) + std::u16string{u"07u0041"});
    }
  }

  SECTION("Surrogate pairs read back as the same code units")
  {
    for(const char32_t code_point : {0x10000, 0x1f600, 0x10ffff})
    {
      INFO("code point " << static_cast<unsigned>(code_point));
      const char16_t high =
        static_cast<char16_t>(0xd800 + ((code_point - 0x10000) >> 10));
      const char16_t low =
        static_cast<char16_t>(0xdc00 + ((code_point - 0x10000) & 0x3ff));
      const std::string utf8{
        static_cast<char>(0xf0 | (code_point >> 18)),
        static_cast<char>(0x80 | ((code_point >> 12) & 0x3f)),
        static_cast<char>(0x80 | ((code_point >> 6) & 0x3f)),
        static_cast<char>(0x80 | (code_point & 0x3f))};
      const std::u16string expected{high, low};
      REQUIRE(
        read_java_literal(
          literal(modified_utf8(high) + modified_utf8(low)), '"') == expected);
      REQUIRE(read_java_literal(literal(utf8), '"') == expected);
    }
  }
}

TEST_CASE(
  "expr2java writes Java character literals",
  "[core][java_bytecode][expr2java]")
{
  symbol_tablet symbol_table;
  const namespacet ns{symbol_table};
  const auto literal = [&ns](const char16_t unit)
  { return expr2java(from_integer(unit, java_char_type()), ns); };

  REQUIRE(literal(u'a') == "'a'");
  REQUIRE(literal(u'\'') == R"('\'')");
  REQUIRE(literal(u'\\') == R"('\\')");
  REQUIRE(literal(u'\n') == R"('\n')");
  REQUIRE(literal(0x0b) == R"('\u000b')");
  REQUIRE(literal(0xe9) == R"('\u00e9')");
  REQUIRE(literal(0xd800) == R"('\ud800')");
  REQUIRE(literal(0xffff) == R"('\uffff')");

  for(char32_t unit = 0; unit <= 0xffff; ++unit)
  {
    INFO("code unit " << static_cast<unsigned>(unit));
    REQUIRE(
      read_java_literal(literal(static_cast<char16_t>(unit)), '\'') ==
      std::u16string{static_cast<char16_t>(unit)});
  }
}
