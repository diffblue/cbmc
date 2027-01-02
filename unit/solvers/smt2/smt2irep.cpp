// Author: Diffblue Ltd.

#include <testing-utils/smt2irep.h>
#include <testing-utils/use_catch.h>

TEST_CASE("smt2irep error handling", "[core][solvers][smt2]")
{
  CHECK_THAT(
    smt2irep("|"), smt2_parser_error_containingt{"EOF within quoted symbol"});
  CHECK_THAT(
    smt2irep(":"),
    smt2_parser_error_containingt{"expecting symbol after colon"});
  CHECK_THAT(
    smt2irep(":foo"), smt2_parser_error_containingt{"unexpected token"});
  CHECK(smt2irep("") == smt2_parser_test_resultt{{}, ""});
  CHECK_THAT(
    smt2irep("("), smt2_parser_error_containingt{"unexpected end of file"});
  CHECK_THAT(smt2irep(")"), smt2_parser_error_containingt{"unexpected ')'"});
  CHECK_THAT(
    smt2irep("#"),
    smt2_parser_error_containingt{"unexpected EOF in numeral token"});
  CHECK_THAT(
    smt2irep("#0"), smt2_parser_error_containingt{"unknown numeral token"});
  CHECK_THAT(
    smt2irep("\\"), smt2_parser_error_containingt{"unexpected character '\\'"});
}

TEST_CASE("smt2irept parse single tokens", "[core][solvers][smt2]")
{
  CHECK(
    smt2irep("|example_symbol|") ==
    smt2_parser_success({"example_symbol", {}, {}}));
  CHECK(
    smt2irep("\"example string literal\"") ==
    smt2_parser_success({"example string literal", {}, {}}));
  CHECK(smt2irep("#b00101010") == smt2_parser_success({"#b00101010", {}, {}}));
  CHECK(smt2irep("#x2A") == smt2_parser_success({"#x2A", {}, {}}));
}

TEST_CASE(
  "smt2irept marks quoted symbols and string literals",
  "[core][solvers][smt2]")
{
  // A quoted symbol or a string literal can have the text of a numeral. The
  // comments ID_C_quoted and ID_C_string_constant tell them apart. As
  // `irept::operator==` ignores comments, compare with `full_eq`.
  const auto parse = [](const std::string &input)
  {
    const auto result = smt2irep(input);
    REQUIRE(result.messages.empty());
    REQUIRE(result.parsed_output.has_value());
    return *result.parsed_output;
  };
  const irept numeral{"#x2a"};
  irept quoted_symbol{"#x2a"};
  quoted_symbol.set(ID_C_quoted, true);
  irept string_literal{"#x2a"};
  string_literal.set(ID_C_string_constant, true);
  CHECK(parse("#x2a").full_eq(numeral));
  CHECK(parse("|#x2a|").full_eq(quoted_symbol));
  CHECK(parse("\"#x2a\"").full_eq(string_literal));
  CHECK(parse("(#x2a |#x2a| \"#x2a\")")
          .full_eq(irept{"", {}, {numeral, quoted_symbol, string_literal}}));
  CHECK(parse("|#x2a|") == numeral);
  CHECK(parse("42").full_eq(irept{"42"}));
  CHECK(parse("foo").full_eq(irept{"foo"}));
  irept quoted_foo{"foo"};
  quoted_foo.set(ID_C_quoted, true);
  CHECK(parse("|foo|").full_eq(quoted_foo));
}

TEST_CASE("smt2irept comments", "[core][solvers][smt2]")
{
  CHECK(smt2irep(";") == smt2_parser_test_resultt{{}, ""});
  CHECK(smt2irep(";foobar") == smt2_parser_test_resultt{{}, ""});
  CHECK(
    smt2irep("|example_symbol|;foobar") ==
    smt2_parser_success({"example_symbol", {}, {}}));
  CHECK(
    smt2irep(";foobar\n|example_symbol|") ==
    smt2_parser_success({"example_symbol", {}, {}}));
}

TEST_CASE("smt2irept parse with sub trees", "[core][solvers][smt2]")
{
  CHECK(smt2irep("()") == smt2_parser_success({}));
  const irept foo_symbol{"foo", {}, {}};
  CHECK(
    smt2irep("(|foo|)") == smt2_parser_success(irept{"", {}, {foo_symbol}}));
  const irept bar_symbol{"bar", {}, {}};
  CHECK(
    smt2irep("(|foo| |bar|)") ==
    smt2_parser_success(irept{"", {}, {foo_symbol, bar_symbol}}));
  const irept baz_symbol{"baz", {}, {}};
  CHECK(
    smt2irep("(|foo| |bar| |baz|)") ==
    smt2_parser_success(irept{"", {}, {foo_symbol, bar_symbol, baz_symbol}}));
  CHECK(smt2irep("(())") == smt2_parser_success({"", {}, {{}}}));
  CHECK(smt2irep("(() ())") == smt2_parser_success({"", {}, {{}, {}}}));
  CHECK(smt2irep("(() () ())") == smt2_parser_success({"", {}, {{}, {}, {}}}));
  CHECK(
    smt2irep("(|foo| () |bar|)") ==
    smt2_parser_success({"", {}, {foo_symbol, {}, bar_symbol}}));
  CHECK(
    smt2irep("(|foo| (|bar|) |baz|)") ==
    smt2_parser_success(
      {"", {}, {foo_symbol, {"", {}, {bar_symbol}}, baz_symbol}}));
  CHECK(
    smt2irep("((|foo| |bar| |baz|) (|baz| |bar| |foo|))") ==
    smt2_parser_success(
      {"",
       {},
       {irept{"", {}, {foo_symbol, bar_symbol, baz_symbol}},
        irept{"", {}, {baz_symbol, bar_symbol, foo_symbol}}}}));
}
