// Author: Diffblue Ltd.

#include <util/arith_tools.h>
#include <util/invariant.h>
#include <util/mp_arith.h> // IWYU pragma: keep

#include <solvers/smt2_incremental/ast/smt_responses.h>
#include <solvers/smt2_incremental/smt_response_validation.h>
#include <solvers/smt2_incremental/theories/smt_array_theory.h>
#include <testing-utils/smt2irep.h>
#include <testing-utils/use_catch.h>

// Debug printer for `smt_responset`. This will be used by the catch framework
// for printing in the case of failed checks / requirements.
std::ostream &
operator<<(std::ostream &output_stream, const smt_responset &response)
{
  output_stream << response.pretty();
  return output_stream;
}

TEST_CASE("response_or_errort storage", "[core][smt2_incremental]")
{
  SECTION("Error response")
  {
    const std::string message{"Test error message"};
    const response_or_errort<smt_responset> error{
      std::vector<std::string>{{message}}};
    CHECK_FALSE(error.get_if_valid());
    CHECK(*error.get_if_error() == std::vector<std::string>{message});
  }
  SECTION("Valid response")
  {
    const response_or_errort<smt_responset> valid{smt_unsupported_responset{}};
    CHECK_FALSE(valid.get_if_error());
    CHECK(*valid.get_if_valid() == smt_unsupported_responset{});
  }
}

TEST_CASE("Validation of check-sat repsonses", "[core][smt2_incremental]")
{
  CHECK(
    *validate_smt_response(*smt2irep("sat").parsed_output, {}).get_if_valid() ==
    smt_check_sat_responset{smt_sat_responset{}});
  CHECK(
    *validate_smt_response(*smt2irep("unsat").parsed_output, {})
       .get_if_valid() == smt_check_sat_responset{smt_unsat_responset{}});
  CHECK(
    *validate_smt_response(*smt2irep("unknown").parsed_output, {})
       .get_if_valid() == smt_check_sat_responset{smt_unknown_responset{}});
}

TEST_CASE("Validation of SMT success response", "[core][smt2_incremental]")
{
  CHECK(
    *validate_smt_response(*smt2irep("success").parsed_output, {})
       .get_if_valid() == smt_success_responset{});
}

TEST_CASE("Validation of SMT unsupported response", "[core][smt2_incremental]")
{
  CHECK(
    *validate_smt_response(*smt2irep("unsupported").parsed_output, {})
       .get_if_valid() == smt_unsupported_responset{});
}

TEST_CASE(
  "Error handling of SMT response validation",
  "[core][smt2_incremental]")
{
  SECTION("Parse tree produced is not a valid SMT-LIB version 2.6 response")
  {
    const response_or_errort<smt_responset> validation_response =
      validate_smt_response(*smt2irep("foobar").parsed_output, {});
    CHECK(
      *validation_response.get_if_error() ==
      std::vector<std::string>{"Invalid SMT response \"foobar\""});
    CHECK(
      *validate_smt_response(*smt2irep("()").parsed_output, {})
         .get_if_error() ==
      std::vector<std::string>{"Invalid SMT response \"\""});
  }
}

TEST_CASE("Validation of SMT error response", "[core][smt2_incremental]")
{
  CHECK(
    *validate_smt_response(
       *smt2irep("(error \"Test error message.\")").parsed_output, {})
       .get_if_valid() == smt_error_responset{"Test error message."});
  CHECK(
    *validate_smt_response(*smt2irep("(error)").parsed_output, {})
       .get_if_error() ==
    std::vector<std::string>{"Error response is missing the error message."});
  CHECK(
    *validate_smt_response(
       *smt2irep("(error \"Test error message1.\" \"Test error message2.\")")
          .parsed_output,
       {})
       .get_if_error() ==
    std::vector<std::string>{"Error response has multiple error messages - \"\n"
                             "0: error\n"
                             "1: Test error message1.\n"
                             "2: Test error message2.\"."});
}

TEST_CASE("smt get-value response validation", "[core][smt2_incremental]")
{
  const auto table_with_identifiers =
    [](const std::vector<std::pair<std::string, smt_sortt>> &identifiers) {
      std::unordered_map<irep_idt, smt_identifier_termt> table;
      for(auto &identifier_pair : identifiers)
      {
        auto &identifier = identifier_pair.first;
        auto &sort = identifier_pair.second;
        table.insert({identifier, smt_identifier_termt{identifier, sort}});
      }
      return table;
    };
  SECTION("Boolean sorted values.")
  {
    const auto identifier_table =
      table_with_identifiers({{"a", smt_bool_sortt{}}});
    const response_or_errort<smt_responset> true_response =
      validate_smt_response(
        *smt2irep("((a true))").parsed_output, identifier_table);
    CHECK(
      *true_response.get_if_valid() ==
      smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
        smt_identifier_termt{"a", smt_bool_sortt{}},
        smt_bool_literal_termt{true}}}});
    const response_or_errort<smt_responset> false_response =
      validate_smt_response(
        *smt2irep("((a false))").parsed_output, identifier_table);
    CHECK(
      *false_response.get_if_valid() ==
      smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
        smt_identifier_termt{"a", smt_bool_sortt{}},
        smt_bool_literal_termt{false}}}});
  }
  SECTION("Bit vector sorted values.")
  {
    const auto identifier_table =
      table_with_identifiers({{"a", smt_bit_vector_sortt{8}}});
    SECTION("Hex value")
    {
      const response_or_errort<smt_responset> response_255 =
        validate_smt_response(
          *smt2irep("((a #xff))").parsed_output, identifier_table);
      CHECK(
        *response_255.get_if_valid() ==
        smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
          smt_identifier_termt{"a", smt_bit_vector_sortt{8}},
          smt_bit_vector_constant_termt{255, 8}}}});
    }
    SECTION("Binary value")
    {
      const response_or_errort<smt_responset> response_42 =
        validate_smt_response(
          *smt2irep("((a #b00101010))").parsed_output, identifier_table);
      CHECK(
        *response_42.get_if_valid() ==
        smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
          smt_identifier_termt{"a", smt_bit_vector_sortt{8}},
          smt_bit_vector_constant_termt{42, 8}}}});
    }
    SECTION("Letters in hex values")
    {
      // The letters a to f and A to F are hexadecimal digits.
      const response_or_errort<smt_responset> response_letters =
        validate_smt_response(
          *smt2irep("((b #xaAbBcCdDeEfF))").parsed_output,
          table_with_identifiers({{"b", smt_bit_vector_sortt{48}}}));
      REQUIRE(response_letters.get_if_valid());
      CHECK(
        *response_letters.get_if_valid() ==
        smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
          smt_identifier_termt{"b", smt_bit_vector_sortt{48}},
          smt_bit_vector_constant_termt{
            string2integer("AABBCCDDEEFF", 16), 48}}}});
      // Other letters are not. The tokenizer ends a `#x` numeral at the first
      // character which is not a hexadecimal digit, so only a quoted symbol
      // or a string literal can contain one.
      for(const std::string value : {"#x1G", "#xg2", "#xFz", "#x0Z"})
      {
        for(const std::string &term : {"|" + value + "|", "\"" + value + "\""})
        {
          INFO("term: " + term);
          const response_or_errort<smt_responset> response =
            validate_smt_response(
              *smt2irep("((a " + term + "))").parsed_output, identifier_table);
          REQUIRE(response.get_if_error());
          CHECK(
            *response.get_if_error() ==
            std::vector<std::string>{
              "Unrecognised SMT term - \"" + value + "\"."});
        }
      }
    }
    SECTION("Quoted symbols and string literals")
    {
      // In SMT-LIB, |#x2a| is a symbol and "#x2a" is a string literal.
      // Neither is the numeral #x2a, although `smt2irep` gives all three the
      // same id.
      for(const std::string value : {"#x2a", "#b00101010"})
      {
        for(const std::string &term : {"|" + value + "|", "\"" + value + "\""})
        {
          INFO("term: " + term);
          const response_or_errort<smt_responset> response =
            validate_smt_response(
              *smt2irep("((a " + term + "))").parsed_output, identifier_table);
          REQUIRE(response.get_if_error());
          CHECK(
            *response.get_if_error() ==
            std::vector<std::string>{
              "Unrecognised SMT term - \"" + value + "\"."});
        }
      }
      // A quoted symbol is still a symbol, here the identifier a.
      const response_or_errort<smt_responset> quoted_identifier_response =
        validate_smt_response(
          *smt2irep("((|a| #x2a))").parsed_output, identifier_table);
      REQUIRE(quoted_identifier_response.get_if_valid());
      CHECK(
        *quoted_identifier_response.get_if_valid() ==
        smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
          smt_identifier_termt{"a", smt_bit_vector_sortt{8}},
          smt_bit_vector_constant_termt{42, 8}}}});
    }
    SECTION("Array values")
    {
      // Construction of select part of response
      const smt_bit_vector_constant_termt index_term(
        0xA, smt_bit_vector_sortt(32));
      const smt_sortt value_sort(smt_bit_vector_sortt(32));
      const smt_identifier_termt array_term(
        "b", smt_array_sortt(index_term.get_sort(), value_sort));
      const smt_function_application_termt select =
        smt_array_theoryt::select(array_term, index_term);
      // Identifier table needs to contain identifier of array
      const auto identifier_table = table_with_identifiers(
        {{"b",
          smt_array_sortt{
            smt_bit_vector_sortt{32}, smt_bit_vector_sortt{32}}}});

      SECTION("Valid application of smt_array_theoryt::select")
      {
        const response_or_errort<smt_responset> response_get_select =
          validate_smt_response(
            *smt2irep("(((select |b| (_ bv10 32)) #x0000002a))").parsed_output,
            identifier_table);
        CHECK(
          *response_get_select.get_if_valid() ==
          smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
            select, smt_bit_vector_constant_termt{0x2A, 32}}}});
      }
      SECTION("Invalid due to selecting from non-array")
      {
        const response_or_errort<smt_responset> response_get_select =
          validate_smt_response(
            *smt2irep("(((select (_ bv10 32) (_ bv10 32)) #x0000002a))")
               .parsed_output,
            identifier_table);
        CHECK(
          *response_get_select.get_if_error() ==
          std::vector<std::string>{
            "\"select\" may only select from an array."});
      }
      SECTION("Invalid due to selecting invalid index sort")
      {
        const response_or_errort<smt_responset> response_get_select =
          validate_smt_response(
            *smt2irep("(((select |b| (_ bv10 16)) #x0000002a))").parsed_output,
            identifier_table);
        CHECK(
          *response_get_select.get_if_error() ==
          std::vector<std::string>{
            "Sort of arrays index must match the sort of the index supplied."});
      }
    }
    SECTION("Descriptors which are bit vector constants")
    {
      const response_or_errort<smt_responset> response_descriptor =
        validate_smt_response(
          *smt2irep("(((_ bv255 8) #x2A))").parsed_output, {});
      CHECK(
        *response_descriptor.get_if_valid() ==
        smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
          smt_bit_vector_constant_termt{255, 8},
          smt_bit_vector_constant_termt{42, 8}}}});
      SECTION("Invalid bit vector constants")
      {
        SECTION("Value too large for width")
        {
          const response_or_errort<smt_responset> pair_value_response =
            validate_smt_response(
              *smt2irep("(((_ bv256 8) #xff))").parsed_output, {});
          CHECK(
            *pair_value_response.get_if_error() ==
            std::vector<std::string>{"Unrecognised SMT term - \"\n"
                                     "0: _\n"
                                     "1: bv256\n"
                                     "2: 8\"."});
        }
        SECTION("Value missing bv prefix.")
        {
          const response_or_errort<smt_responset> pair_value_response =
            validate_smt_response(
              *smt2irep("(((_ 42 8) #xff))").parsed_output, {});
          CHECK(
            *pair_value_response.get_if_error() ==
            std::vector<std::string>{"Unrecognised SMT term - \"\n"
                                     "0: _\n"
                                     "1: 42\n"
                                     "2: 8\"."});
        }
        SECTION("Hex value.")
        {
          const response_or_errort<smt_responset> pair_value_response =
            validate_smt_response(
              *smt2irep("(((_ bv2A 8) #xff))").parsed_output, {});
          CHECK(
            *pair_value_response.get_if_error() ==
            std::vector<std::string>{"Unrecognised SMT term - \"\n"
                                     "0: _\n"
                                     "1: bv2A\n"
                                     "2: 8\"."});
        }
        SECTION("Zero width.")
        {
          const response_or_errort<smt_responset> pair_value_response =
            validate_smt_response(
              *smt2irep("(((_ bv0 0) #xff))").parsed_output, {});
          CHECK(
            *pair_value_response.get_if_error() ==
            std::vector<std::string>{"Unrecognised SMT term - \"\n"
                                     "0: _\n"
                                     "1: bv0\n"
                                     "2: 0\"."});
        }
        SECTION("Malformed width.")
        {
          // The width must be a decimal numeral, which a quoted symbol or a
          // string literal is not. Invariant failures throw, so that they fail
          // this test rather than aborting the test run.
          const cbmc_invariants_should_throwt invariants_throw;
          for(const std::string width : {"|8x|", "-8", "|8|", "\"8\""})
          {
            INFO("width: " + width);
            const std::string printed_width =
              width.front() == '|' || width.front() == '"'
                ? width.substr(1, width.size() - 2)
                : width;
            const response_or_errort<smt_responset> pair_value_response =
              validate_smt_response(
                *smt2irep("(((_ bv1 " + width + ") #xff))").parsed_output, {});
            REQUIRE(pair_value_response.get_if_error());
            CHECK(
              *pair_value_response.get_if_error() ==
              std::vector<std::string>{
                "Unrecognised SMT term - \"\n"
                "0: _\n"
                "1: bv1\n"
                "2: " +
                printed_width + "\"."});
          }
        }
        SECTION("Large width.")
        {
          // CBMC cannot represent bit vector constants of 2^32 bits or more.
          // These widths failed invariants of `power` and `numeric_cast_v`,
          // or, for 2^64 - 1, took too long to compute 2^width. Invariant
          // failures throw, so that they fail this test rather than aborting
          // the test run.
          const cbmc_invariants_should_throwt invariants_throw;
          for(const std::string &width : std::vector<std::string>{
                "4294967296",
                "18446744073709551615",
                "18446744073709551616",
                "18446744073709551624",
                std::string(1000, '9')})
          {
            INFO("width: " + width);
            const response_or_errort<smt_responset> pair_value_response =
              validate_smt_response(
                *smt2irep("(((_ bv1 " + width + ") #xff))").parsed_output, {});
            REQUIRE(pair_value_response.get_if_error());
            CHECK(
              *pair_value_response.get_if_error() ==
              std::vector<std::string>{
                "Unrecognised SMT term - \"\n"
                "0: _\n"
                "1: bv1\n"
                "2: " +
                width + "\"."});
          }
        }
        SECTION("Value against width.")
        {
          // The value must be less than 2^width.
          for(const std::size_t width : {1, 8, 64, 1000})
          {
            INFO("width: " + std::to_string(width));
            const mp_integer largest = power(2, width) - 1;
            const auto validate_indexed = [&](const mp_integer &value)
            {
              return validate_smt_response(
                *smt2irep(
                   "((a (_ bv" + integer2string(value) + " " +
                   std::to_string(width) + ")))")
                   .parsed_output,
                table_with_identifiers({{"a", smt_bit_vector_sortt{width}}}));
            };
            const response_or_errort<smt_responset> largest_response =
              validate_indexed(largest);
            REQUIRE(largest_response.get_if_valid());
            CHECK(
              *largest_response.get_if_valid() ==
              smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
                smt_identifier_termt{"a", smt_bit_vector_sortt{width}},
                smt_bit_vector_constant_termt{largest, width}}}});
            CHECK(validate_indexed(0).get_if_valid());
            CHECK(validate_indexed(largest + 1).get_if_error());
          }
        }
      }
    }
  }
  SECTION("Multiple valuation pairs.")
  {
    const auto identifier_table = table_with_identifiers(
      {{"a", smt_bool_sortt{}}, {"b", smt_bool_sortt{}}});
    const response_or_errort<smt_responset> two_pair_response =
      validate_smt_response(
        *smt2irep("((a true) (b false))").parsed_output, identifier_table);
    CHECK(
      *two_pair_response.get_if_valid() ==
      smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
                                 smt_identifier_termt{"a", smt_bool_sortt{}},
                                 smt_bool_literal_termt{true}},
                               smt_get_value_responset::valuation_pairt{
                                 smt_identifier_termt{"b", smt_bool_sortt{}},
                                 smt_bool_literal_termt{false}}}});
  }
  SECTION("Invalid terms.")
  {
    const auto identifier_table = table_with_identifiers(
      {{"a", smt_bit_vector_sortt{16}}, {"b", smt_bit_vector_sortt{16}}});
    const response_or_errort<smt_responset> empty_value_response =
      validate_smt_response(
        *smt2irep("((a ())))").parsed_output, identifier_table);
    CHECK(
      *empty_value_response.get_if_error() ==
      std::vector<std::string>{"Unrecognised SMT term - \"\"."});
    const response_or_errort<smt_responset> unknown_identifier_response =
      validate_smt_response(
        *smt2irep("((foo bar)))").parsed_output, identifier_table);
    CHECK(
      *unknown_identifier_response.get_if_error() ==
      std::vector<std::string>{
        "Unrecognised SMT term - \"foo\".",
        "Unrecognised SMT term - \"bar\"."});
    const response_or_errort<smt_responset> pair_value_response =
      validate_smt_response(
        *smt2irep("((a (#xF00D #xBAD))))").parsed_output, identifier_table);
    CHECK(
      *pair_value_response.get_if_error() ==
      std::vector<std::string>{"Unrecognised SMT term - \"\n"
                               "0: #xF00D\n"
                               "1: #xBAD\"."});
    const response_or_errort<smt_responset> two_pair_value_response =
      validate_smt_response(
        *smt2irep("((a (#xF00D #xBAD)) (b (#xDEAD #xFA11)))").parsed_output,
        identifier_table);
    CHECK(
      *two_pair_value_response.get_if_error() ==
      std::vector<std::string>{"Unrecognised SMT term - \"\n"
                               "0: #xF00D\n"
                               "1: #xBAD\".",
                               "Unrecognised SMT term - \"\n"
                               "0: #xDEAD\n"
                               "1: #xFA11\"."});
    const response_or_errort<smt_responset> empty_descriptor_response =
      validate_smt_response(*smt2irep("((() true))").parsed_output, {});
    CHECK(
      *empty_descriptor_response.get_if_error() ==
      std::vector<std::string>{"Unrecognised SMT term - \"\"."});
    const response_or_errort<smt_responset> empty_pair =
      validate_smt_response(*smt2irep("((() ())))").parsed_output, {});
    CHECK(
      *empty_pair.get_if_error() ==
      std::vector<std::string>{
        "Unrecognised SMT term - \"\".", "Unrecognised SMT term - \"\"."});
    SECTION("Mismatched descriptor and value sorts")
    {
      const response_or_errort<smt_responset> mismatched_pair =
        validate_smt_response(
          *smt2irep("((foo #x2A)))").parsed_output,
          table_with_identifiers({{"foo", smt_bool_sortt{}}}));
      CHECK(
        *mismatched_pair.get_if_error() ==
        std::vector<std::string>{"Mismatched descriptor and value sorts in - \n"
                                 "0: foo\n"
                                 "1: #x2A\n"
                                 "Descriptor has sort Bool\n"
                                 "Value has sort (_ BitVec 8)"});
    }
  }
}

TEST_CASE(
  "smt get-value response validation of long bit vector literals",
  "[core][smt2_incremental]")
{
  // Solvers print bit vector values with one digit per bit or per four bits,
  // which takes hundreds of thousands of characters for large values.
  // Matching these with `std::regex` overflowed the stack.
  const std::size_t length = 1000000;
  // Validates the get-value response `((a <value>))`, where `a` has a bit
  // vector sort of the given width.
  const auto validate = [](const std::string &value, std::size_t width)
  {
    const std::unordered_map<irep_idt, smt_identifier_termt> identifier_table{
      {"a", smt_identifier_termt{"a", smt_bit_vector_sortt{width}}}};
    return validate_smt_response(
      *smt2irep("((a " + value + "))").parsed_output, identifier_table);
  };
  const auto expected_response = [](const mp_integer &value, std::size_t width)
  {
    return smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
      smt_identifier_termt{"a", smt_bit_vector_sortt{width}},
      smt_bit_vector_constant_termt{value, width}}}};
  };
  const auto unrecognised = [](const std::string &printed_term)
  {
    return std::vector<std::string>{
      "Unrecognised SMT term - \"" + printed_term + "\"."};
  };
  const auto unrecognised_indexed = [&](const std::string &index)
  { return unrecognised("\n0: _\n1: " + index + "\n2: 8"); };
  SECTION("Binary literal")
  {
    const auto response = validate(
      "#b" + std::string(length - 64, '0') + std::string(64, '1'), length);
    REQUIRE(response.get_if_valid());
    CHECK(
      *response.get_if_valid() == expected_response(power(2, 64) - 1, length));
  }
  SECTION("Hexadecimal literal")
  {
    const auto response = validate(
      "#x" + std::string(length - 16, '0') + "0123456789abcDEF", 4 * length);
    REQUIRE(response.get_if_valid());
    CHECK(
      *response.get_if_valid() ==
      expected_response(string2integer("0123456789ABCDEF", 16), 4 * length));
  }
  SECTION("Indexed literal")
  {
    const auto response =
      validate("(_ bv" + std::string(length, '0') + "42 8)", 8);
    REQUIRE(response.get_if_valid());
    CHECK(*response.get_if_valid() == expected_response(42, 8));
  }
  SECTION("Malformed long literals")
  {
    // Quoted symbols are the only way to get these past the tokenizer.
    const std::string binary = "#b" + std::string(length, '1') + "2";
    CHECK(
      *validate("|" + binary + "|", length).get_if_error() ==
      unrecognised(binary));
    const std::string hex = "#x" + std::string(length, 'F') + "-";
    CHECK(
      *validate("|" + hex + "|", 4 * length).get_if_error() ==
      unrecognised(hex));
    const std::string index = "bv" + std::string(length, '1') + "x";
    CHECK(
      *validate("(_ " + index + " 8)", 8).get_if_error() ==
      unrecognised_indexed(index));
  }
  SECTION("Malformed short literals")
  {
    CHECK(*validate("#b", 8).get_if_error() == unrecognised("#b"));
    CHECK(*validate("#x", 8).get_if_error() == unrecognised("#x"));
    CHECK(*validate("|#b012|", 8).get_if_error() == unrecognised("#b012"));
    CHECK(*validate("|#xAB-|", 8).get_if_error() == unrecognised("#xAB-"));
    CHECK(*validate("|#B1|", 8).get_if_error() == unrecognised("#B1"));
    for(const std::string index : {"bv", "bv1a", "xbv1", "bv-1", "BV1"})
    {
      INFO("index: " + index);
      CHECK(
        *validate("(_ " + index + " 8)", 8).get_if_error() ==
        unrecognised_indexed(index));
    }
  }
}
