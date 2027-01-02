/*******************************************************************\

 Module: Unit tests for `format` function on expressions

 Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/format_expr.h>
#include <util/std_expr.h>
#include <util/std_types.h>
#include <util/string_constant.h>

#include <testing-utils/use_catch.h>

TEST_CASE(
  "Format an expression with a format hook",
  "[core][util][format_hook]")
{
  irep_idt custom_id("custom_id");
  add_format_hook(
    custom_id, [](std::ostream &out, const exprt &expr) -> std::ostream & {
      out << "output";
      return out;
    });
  REQUIRE(format_to_string(exprt{custom_id}) == "output");
}

TEST_CASE("Format a bv-typed constant", "[core][util][format_expr]")
{
  auto value = make_bvrep(4, [](std::size_t index) { return index != 2; });
  auto expr = constant_exprt{value, bv_typet{4}};
  REQUIRE(format_to_string(expr) == "[1011]");
}

TEST_CASE(
  "Format a constant of a bit-field of enumeration type",
  "[core][util][format_expr]")
{
  // the signedness of the enumeration's underlying type is unknown without a
  // namespace, so the constant has no numerical interpretation
  auto value = make_bvrep(2, [](std::size_t index) { return index == 0; });
  auto expr =
    constant_exprt{value, c_bit_field_typet{c_enum_tag_typet{"tag-align"}, 2}};
  REQUIRE(format_to_string(expr) == "[01]");

  auto signed_field =
    constant_exprt{value, c_bit_field_typet{signedbv_typet{8}, 2}};
  REQUIRE(format_to_string(signed_field) == "1");
}

TEST_CASE("Format a string constant", "[core][util][format_expr]")
{
  // well-formed UTF-8 of printable characters is kept; control characters,
  // bytes that are not well-formed UTF-8, quotes and backslashes are escaped,
  // and a digit that follows a numeric escape sequence starts a new literal
  std::string bytes = "caf\xc3\xa9 \x01\x1b[0m\xff\xc2\x85\"\\\n";
  bytes += '\0';
  bytes += '1';
  REQUIRE(
    format_to_string(string_constantt{bytes}) ==
    "\"caf\xc3\xa9 \\001\\033[0m\\377\\302\\205\\\"\\\\\\n\\0\" \"1\"");

  // constants of string type are written in the same way
  REQUIRE(
    format_to_string(constant_exprt{"a\x01\"", string_typet{}}) ==
    "\"a\\001\\\"\"");
}
