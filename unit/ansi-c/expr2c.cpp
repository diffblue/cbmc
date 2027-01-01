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
#include <util/escape_string.h>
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

TEST_CASE("wide character types to C", "[core][ansi-c][expr2c]")
{
  config.ansi_c.mode = configt::ansi_ct::flavourt::GCC;
  config.ansi_c.set_arch_spec_x86_64();
  // the types of wide string literals are typedef names of <stddef.h> and
  // <uchar.h>, which need not be included: write the underlying types
  CHECK(type2c(wchar_t_type(), empty_namespace) == "int");
  CHECK(type2c(char16_t_type(), empty_namespace) == "unsigned short int");
  CHECK(
    type2c(
      array_typet{char32_t_type(), from_integer(3, c_index_type())},
      empty_namespace) == "unsigned int [3l]");
}

/// An array of constants of type \p element_type with the values \p values
/// that is marked as the result of a string literal.
static array_exprt
string_literal_array(const std::vector<mp_integer> &values, typet element_type)
{
  array_exprt result{
    {}, array_typet{element_type, from_integer(values.size(), size_type())}};
  for(const auto &value : values)
    result.add_to_operands(from_integer(value, element_type));
  result.set(ID_C_string_constant, true);
  return result;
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

  // wide strings, with the terminating zero; wchar_t is a signed type
  const array_exprt wide = string_literal_array(
    {'a', 0, '1', 0x7f, 0xe9, -1, '?', '?', 0}, wchar_t_type());
  CHECK(
    expr2c(wide, empty_namespace) ==
    "L\"a\\0\" L\"1\\x7f\303\251\\xffffffff?\\?\"");
  CHECK(
    expr2c(wide, empty_namespace, ascii) ==
    R"(L"a\0" L"1\x7f\xe9\xffffffff?\?")");
  const array_exprt utf16 =
    string_literal_array({1, 'f', 0x20ac, 'g', 0}, char16_t_type());
  CHECK(expr2c(utf16, empty_namespace) == "u\"\\x1\" u\"f\342\202\254g\"");
  CHECK(expr2c(utf16, empty_namespace, ascii) == R"(u"\x1" u"f\x20acg")");
  // a surrogate pair (U+1F600) and a lone surrogate
  const array_exprt surrogates = string_literal_array(
    {0xd83d, 0xde00, 'a', 0xd800, 'b', 0xdc00, 0}, char16_t_type());
  CHECK(
    expr2c(surrogates, empty_namespace) ==
    "u\"\360\237\230\200a\\xd800\" u\"b\\xdc00\"");
  CHECK(
    expr2c(surrogates, empty_namespace, ascii) ==
    R"(u"\xd83d\xde00" u"a\xd800" u"b\xdc00")");
  // control characters, noncharacters and code points beyond U+10FFFF
  CHECK(
    expr2c(
      string_literal_array(
        {0x85, 0xfffe, 0x10ffff, 0x110000, 0}, wchar_t_type()),
      empty_namespace) == R"(L"\x85\xfffe\x10ffff\x110000")");
  // the terminating zero was dropped
  CHECK(
    expr2c(string_literal_array({'a', 'b'}, wchar_t_type()), empty_namespace) ==
    "{ 97, 98 }");
  // arrays of char are escaped as string constants are; char is signed
  CHECK(
    expr2c(
      string_literal_array({'a', 0, '1', -1, 0}, char_type()),
      empty_namespace) == R"("a\0" "1\377")");
  CHECK(
    expr2c(
      string_literal_array({0xc3 - 0x100, 0xa9 - 0x100, 0}, char_type()),
      empty_namespace) == "\"\303\251\"");
  CHECK(
    expr2c(
      string_literal_array({0xc3 - 0x100, 0xa9 - 0x100, 0}, char_type()),
      empty_namespace,
      ascii) == R"("\303\251")");

  // char32_t has the same representation as wchar_t on arm64
  config.ansi_c.set_arch_spec_arm("arm64");
  REQUIRE(char32_t_type() == wchar_t_type());
  const array_exprt utf32 =
    string_literal_array({0x1f600, 'a', 0}, char32_t_type());
  CHECK(expr2c(utf32, empty_namespace) == "U\"\360\237\230\200a\"");
  CHECK(expr2c(utf32, empty_namespace, ascii) == R"(U"\x1f600" U"a")");
  CHECK(
    expr2c(string_literal_array({'a', 0}, wchar_t_type()), empty_namespace) ==
    R"(L"a")");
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

  // wide strings: code units followed by digits and other characters; CBMC's
  // front-end reads UTF-8 in wide string literals as one code unit per byte,
  // so only check the output that escapes all code units beyond ASCII
  const std::vector<char32_t> code_units{
    0, 1, '\n', '?', 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x20ac, 0xd800, 0xffff};
  const std::vector<char32_t> next{
    0, '0', '7', '8', '9', 'a', 'f', 'A', 'F', 'g', '?', '=', 0x80};
  const std::vector<std::pair<std::string, std::size_t>> prefixes{
    {"L", 32}, {"u", 16}, {"U", 32}};
  for(const char32_t first : code_units)
  {
    for(const char32_t second : next)
    {
      for(const auto &prefix_and_width : prefixes)
      {
        const std::string &prefix = prefix_and_width.first;
        const std::basic_string<char32_t> value{first, second};
        const std::string escaped =
          escape_wide_string(value, prefix, prefix_and_width.second, true);
        REQUIRE(std::all_of(
          escaped.begin(),
          escaped.end(),
          [](char c) { return c >= ' ' && c <= '~'; }));
        const exprt parsed =
          convert_string_literal(prefix + '"' + escaped + '"');
        REQUIRE(parsed.operands().size() == 3);
        for(std::size_t i = 0; i < 2; ++i)
        {
          const auto &constant = to_constant_expr(parsed.operands()[i]);
          REQUIRE(
            bvrep2integer(
              constant.get_value(),
              to_bitvector_type(constant.type()).get_width(),
              false) == value[i]);
        }
      }
    }
  }
}
