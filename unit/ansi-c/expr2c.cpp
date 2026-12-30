/*******************************************************************\

Module: Unit test for expr2c

Author: Diffblue

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/ieee_float.h>
#include <util/std_code.h>
#include <util/string_constant.h>
#include <util/unicode.h>

#include <ansi-c/c_misc.h>
#include <ansi-c/expr2c.h>
#include <ansi-c/gcc_types.h>
#include <ansi-c/literals/convert_string_literal.h>
#include <testing-utils/empty_namespace.h>
#include <testing-utils/use_catch.h>

#include <algorithm>

TEST_CASE("rol_2_c_conversion_unsigned", "[core][ansi-c][expr2c]")
{
  auto lhs = from_integer(31, unsignedbv_typet(32));
  auto rhs = from_integer(3, unsignedbv_typet(32));
  auto rol = shift_exprt(lhs, ID_rol, rhs);
  CHECK(expr2c(rol, empty_namespace) == "31 << 3 % 32 | 31 >> 32 - 3 % 32");
}

TEST_CASE("rol_2_c_conversion_signed", "[core][ansi-c][expr2c]")
{
  // The config lines are necessary since when we do casting from signed
  // to unsigned in the rol/ror bit twiddling we need to output a
  // suitable cast type (e.g. "unsigned int" and not
  // "unsigned __CPROVER_bitvector").
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_i386();
  auto lhs = from_integer(31, signedbv_typet(8));
  auto rhs = from_integer(3, signedbv_typet(8));
  auto rol = shift_exprt(lhs, ID_rol, rhs);
  CHECK(
    expr2c(rol, empty_namespace) ==
    "(unsigned char)31 << 3 % 8 | (unsigned char)31 >> 8 - 3 % 8");
}

TEST_CASE("ror_2_c_conversion_unsigned", "[core][ansi-c][expr2c]")
{
  auto lhs = from_integer(31, unsignedbv_typet(32));
  auto rhs = from_integer(3, unsignedbv_typet(32));
  auto ror = shift_exprt(lhs, ID_ror, rhs);
  CHECK(expr2c(ror, empty_namespace) == "31 >> 3 % 32 | 31 << 32 - 3 % 32");
}

TEST_CASE("ror_2_c_conversion_signed", "[core][ansi-c][expr2c]")
{
  // The config lines are necessary since when we do casting from signed
  // to unsigned in the rol/ror bit twiddling we need to output a
  // suitable cast type (e.g. "unsigned int" and not
  // "unsigned __CPROVER_bitvector").
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_i386();
  auto lhs = from_integer(31, integer_bitvector_typet(ID_signedbv, 32));
  auto rhs = from_integer(3, integer_bitvector_typet(ID_signedbv, 32));
  auto ror = shift_exprt(lhs, ID_ror, rhs);
  CHECK(
    expr2c(ror, empty_namespace) ==
    "(unsigned int)31 >> 3 % 32 | (unsigned int)31 << 32 - 3 % 32");
}

TEST_CASE("floating-point types to C", "[core][ansi-c][expr2c]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();
  // _Float128 has the width of long double on x86_64, but is not it
  CHECK(type2c(gcc_float128_type(), empty_namespace) == "_Float128");
  CHECK(type2c(gcc_float32_type(), empty_namespace) == "_Float32");
  CHECK(type2c(long_double_type(), empty_namespace) == "long double");
  // a format of no C type, and its declarator
  const floatbv_typet other = ieee_float_spect{20, 7}.to_type();
  CHECK(type2c(other, empty_namespace) == CPROVER_PREFIX "floatbv[28][20]");
  CHECK(
    expr2c(code_frontend_declt{symbol_exprt{"x", other}}, empty_namespace) ==
    CPROVER_PREFIX "floatbv[28][20] x;");
}

/// The configuration of expr2c for XML and JSON output and for dump-c
static expr2c_configurationt ascii_configuration()
{
  expr2c_configurationt configuration =
    expr2c_configurationt::default_configuration;
  configuration.escape_non_ascii = true;
  return configuration;
}

TEST_CASE("string literals to C", "[core][ansi-c][expr2c]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();

  const expr2c_configurationt ascii = ascii_configuration();

  const auto narrow = [](const std::string &value)
  { return expr2c(string_constantt{value}, empty_namespace); };
  const auto narrow_ascii = [&ascii](const std::string &value)
  { return expr2c(string_constantt{value}, empty_namespace, ascii); };

  // a digit after an octal escape sequence starts a new literal
  CHECK(narrow(std::string{"a\0001", 3}) == R"("a\0" "1")");
  CHECK(narrow("\0012") == R"("\001" "2")");
  CHECK(narrow(std::string{"\08", 2}) == R"("\0" "8")");
  CHECK(narrow("\001f") == R"("\001f")");
  // control characters
  CHECK(narrow("\001\033[0m\177") == R"("\001\033[0m\177")");
  CHECK(narrow("\"\\\a\b\f\n\r\t\v'") == R"("\"\\\a\b\f\n\r\t\v'")");
  // no trigraphs
  CHECK(narrow(std::string(2, '?') + '=') == R"("?\?=")");
  CHECK(narrow(std::string(4, '?')) == R"("?\?\?\?")");
  CHECK(narrow("?a?") == R"("?a?")");
  // character constants
  CHECK(expr2c(from_integer('~', char_type()), empty_namespace) == "'~'");
  CHECK(expr2c(from_integer('?', char_type()), empty_namespace) == "'?'");

  // the UTF-8 of "caf\u00e9 \u65e5\u672c" is kept as it is, unless all bytes
  // beyond ASCII are to be escaped
  const std::string utf8 = "caf\303\251 \346\227\245\346\234\254";
  CHECK(narrow(utf8) == '"' + utf8 + '"');
  CHECK(narrow_ascii(utf8) == R"("caf\303\251 \346\227\245\346\234\254")");
  CHECK(narrow("\303\2511") == "\"\303\2511\"");
  CHECK(narrow_ascii("\303\2511") == R"("\303\251" "1")");
  // bytes that are not well-formed UTF-8 are escaped: an invalid lead byte,
  // a lone continuation byte, truncated sequences, an overlong encoding, a
  // surrogate (U+D800) and a code point beyond U+10FFFF
  CHECK(narrow("\351\377\200") == R"("\351\377\200")");
  CHECK(narrow("\303(\303") == R"("\303(\303")");
  CHECK(narrow("\346\227") == R"("\346\227")");
  CHECK(narrow("\300\257") == R"("\300\257")");
  CHECK(narrow("\355\240\200") == R"("\355\240\200")");
  CHECK(narrow("\364\220\200\200") == R"("\364\220\200\200")");
  // a well-formed sequence after a byte that is not
  CHECK(narrow("\303\303\251") == "\"\\303\303\251\"");
  CHECK(narrow("\3031") == R"("\303" "1")");
  // control characters (U+0085) and noncharacters (U+FDD0, U+FFFE, U+10FFFF)
  // are escaped, other characters (U+00A0, U+FDCF, U+FFFD, U+10000) are not
  CHECK(narrow("\302\205") == R"("\302\205")");
  CHECK(narrow("\357\267\220") == R"("\357\267\220")");
  CHECK(narrow("\357\277\276") == R"("\357\277\276")");
  CHECK(narrow("\364\217\277\277") == R"("\364\217\277\277")");
  const std::string printable =
    "\302\240\357\267\217\357\277\275\360\220\200\200";
  CHECK(narrow(printable) == '"' + printable + '"');
}

/// \return whether \p s is well-formed UTF-8 of characters other than control
///   characters (U+0000 to U+001F, U+007F to U+009F)
static bool is_utf8_without_control_characters(const std::string &s)
{
  for(std::size_t pos = 0; pos < s.size();)
  {
    const auto decoded = decode_utf8(s, pos);
    if(
      !decoded.has_value() || decoded->first < ' ' ||
      (decoded->first >= 0x7f && decoded->first <= 0x9f))
    {
      return false;
    }
    pos += decoded->second;
  }
  return true;
}

TEST_CASE("string literals read back", "[core][ansi-c][expr2c]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();

  // all pairs of bytes, and each byte between question marks
  for(const bool escape_non_ascii : {true, false})
  {
    for(unsigned first = 0; first < 256; ++first)
    {
      std::string value(3, '?');
      value[1] = static_cast<char>(first);
      const std::string literal =
        '"' + MetaString(value, escape_non_ascii) + '"';
      REQUIRE(
        to_string_constant(convert_string_literal(literal)).value() == value);

      for(unsigned second = 0; second < 256; ++second)
      {
        value = {static_cast<char>(first), static_cast<char>(second)};
        const std::string escaped = MetaString(value, escape_non_ascii);
        // printable ASCII only, or UTF-8 without control characters
        if(escape_non_ascii)
        {
          REQUIRE(std::all_of(
            escaped.begin(),
            escaped.end(),
            [](char c) { return c >= ' ' && c <= '~'; }));
        }
        else
          REQUIRE(is_utf8_without_control_characters(escaped));
        // no trigraphs
        REQUIRE(escaped.find("??") == std::string::npos);
        REQUIRE(
          to_string_constant(convert_string_literal('"' + escaped + '"'))
            .value() == value);
      }
    }
  }

  // well-formed UTF-8 of three and four bytes
  for(const std::string value :
      {"\342\202\254", "\357\277\275", "\360\237\230\200", "\364\217\277\275"})
  {
    const std::string escaped = MetaString(value, false);
    REQUIRE(is_utf8_without_control_characters(escaped));
    REQUIRE(
      to_string_constant(convert_string_literal('"' + escaped + '"')).value() ==
      value);
  }
}
