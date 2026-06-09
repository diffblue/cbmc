/*******************************************************************\

 Module: Unit tests for string_literal_length

 Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/cmdline.h>
#include <util/config.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/std_types.h>
#include <util/string_constant.h>

#include <testing-utils/use_catch.h>

TEST_CASE("string_literal_length", "[core][util][string_constant]")
{
  // string_constantt::make_type uses char_type()/c_index_type(), which require
  // a configured architecture.
  cmdlinet cmdline;
  config.set(cmdline);

  // Build the offset-`offset` decay of a string literal: &literal[offset].
  const auto decay = [](const irep_idt &value, const mp_integer &offset)
  {
    return address_of_exprt{index_exprt{
      string_constantt{value}, from_integer(offset, c_index_type())}};
  };

  SECTION("empty literal folds to 0")
  {
    REQUIRE(string_literal_length(decay("", 0)) == 0);
  }
  SECTION("single character folds to 1")
  {
    REQUIRE(string_literal_length(decay("a", 0)) == 1);
  }
  SECTION("length is counted up to the first embedded NUL")
  {
    REQUIRE(string_literal_length(decay(std::string{"a\0b", 3}, 0)) == 1);
  }
  SECTION("multi-character literal folds to its length")
  {
    REQUIRE(string_literal_length(decay("hello", 0)) == 5);
  }
  SECTION("typecasts around the literal are peeled")
  {
    const exprt arg =
      typecast_exprt{decay("hello", 0), pointer_type(char_type())};
    REQUIRE(string_literal_length(arg) == 5);
  }
  SECTION("a constant offset into the literal folds")
  {
    REQUIRE(string_literal_length(decay("hello", 2)) == 3);
    REQUIRE(string_literal_length(decay("hello", 5)) == 0);
    REQUIRE(string_literal_length(decay(std::string{"a\0bc", 4}, 2)) == 2);
  }
  SECTION("an offset beyond the terminating NUL does not fold")
  {
    REQUIRE_FALSE(string_literal_length(decay("hello", 6)).has_value());
  }
  SECTION("adding a constant to the literal folds")
  {
    const plus_exprt sum{decay("hello", 1), from_integer(2, c_index_type())};
    REQUIRE(string_literal_length(sum) == 2);
  }
  SECTION("adding a non-constant to the literal does not fold")
  {
    const plus_exprt sum{decay("hello", 0), symbol_exprt{"i", c_index_type()}};
    REQUIRE_FALSE(string_literal_length(sum).has_value());
  }
  SECTION("a non-literal argument does not fold")
  {
    REQUIRE_FALSE(
      string_literal_length(symbol_exprt{"p", pointer_type(char_type())})
        .has_value());
  }
  SECTION("a conditional between literals does not fold")
  {
    const if_exprt cond{
      symbol_exprt{"c", bool_typet{}}, decay("ab", 0), decay("cdef", 0)};
    REQUIRE_FALSE(string_literal_length(cond).has_value());
  }
  SECTION("adding the literal to a constant folds")
  {
    const plus_exprt sum{
      from_integer(2, c_index_type()),
      decay("hello", 1),
      pointer_type(char_type())};
    REQUIRE(string_literal_length(sum) == 2);
  }
  SECTION("a comma whose left operand has no effect folds")
  {
    const binary_exprt comma{
      symbol_exprt{"i", signed_int_type()},
      ID_comma,
      decay("abc", 0),
      pointer_type(char_type())};
    REQUIRE(string_literal_length(comma) == 3);
  }
  SECTION("a comma around the literal itself folds")
  {
    // `(i, "abc")` decays to &(i, "abc")[0]
    const string_constantt abc{"abc"};
    const exprt arg = address_of_exprt{index_exprt{
      binary_exprt{
        symbol_exprt{"i", signed_int_type()}, ID_comma, abc, abc.type()},
      from_integer(0, c_index_type())}};
    REQUIRE(string_literal_length(arg) == 3);
  }
  SECTION("a comma whose left operand has a side effect does not fold")
  {
    const binary_exprt comma{
      side_effect_expr_nondett{signed_int_type(), source_locationt{}},
      ID_comma,
      decay("abc", 0),
      pointer_type(char_type())};
    REQUIRE_FALSE(string_literal_length(comma).has_value());
  }
  SECTION("a comma whose left operand reads a volatile object does not fold")
  {
    typet volatile_int = signed_int_type();
    volatile_int.set(ID_C_volatile, true);
    const binary_exprt comma{
      symbol_exprt{"v", volatile_int},
      ID_comma,
      decay("abc", 0),
      pointer_type(char_type())};
    REQUIRE_FALSE(string_literal_length(comma).has_value());
  }
  SECTION("casts between pointers to char-sized types are peeled")
  {
    const exprt arg = typecast_exprt{
      typecast_exprt{decay("hello", 0), pointer_type(unsigned_char_type())},
      pointer_type(char_type())};
    REQUIRE(string_literal_length(arg) == 5);
  }
  SECTION("adding to a pointer to a wider type does not fold")
  {
    // (char *)((int *)"abcdefgh" + 1) points to "efgh"; the offset is not a
    // number of bytes
    const plus_exprt sum{
      typecast_exprt{decay("abcdefgh", 0), pointer_type(signed_int_type())},
      from_integer(1, c_index_type())};
    REQUIRE_FALSE(
      string_literal_length(typecast_exprt{sum, pointer_type(char_type())})
        .has_value());
  }
  SECTION("a cast through an integer does not fold")
  {
    // (char *)(unsigned short)"abcd" need not point to the literal
    const exprt arg = typecast_exprt{
      typecast_exprt{decay("abcd", 0), unsigned_short_int_type()},
      pointer_type(char_type())};
    REQUIRE_FALSE(string_literal_length(arg).has_value());
  }
}
