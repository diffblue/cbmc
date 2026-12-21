/*******************************************************************\

Module: Unit tests for c_types.h

Author: Daniel Kroening

\*******************************************************************/

#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/namespace.h>
#include <util/symbol_table.h>

#include <testing-utils/use_catch.h>

TEST_CASE(
  "union_typet::find_widest_union_component with width functor",
  "[core][util][c_types]")
{
  const union_typet union_type{
    {{"a", unsignedbv_typet(8)},
     {"b", unsignedbv_typet(32)},
     {"c", unsignedbv_typet(16)}}};

  SECTION("functor reproducing the default width")
  {
    const auto result = union_type.find_widest_union_component(
      [](const typet &type) -> std::optional<bitst>
      { return bitst{to_unsignedbv_type(type).get_width()}; });
    REQUIRE(result.has_value());
    REQUIRE(result->first.get_name() == "b");
    REQUIRE(result->second == bitst{32});
  }

  SECTION("functor with a different notion of width")
  {
    // the narrowest type is declared to be widest
    const auto result = union_type.find_widest_union_component(
      [](const typet &type) -> std::optional<bitst>
      { return bitst{100 - to_unsignedbv_type(type).get_width()}; });
    REQUIRE(result.has_value());
    REQUIRE(result->first.get_name() == "a");
    REQUIRE(result->second == bitst{92});
  }

  SECTION("functor returning nullopt")
  {
    const auto result = union_type.find_widest_union_component(
      [](const typet &) -> std::optional<bitst> { return {}; });
    REQUIRE(!result.has_value());
  }

  SECTION("ties select the first member")
  {
    const auto result = union_type.find_widest_union_component(
      [](const typet &) -> std::optional<bitst> { return bitst{7}; });
    REQUIRE(result.has_value());
    REQUIRE(result->first.get_name() == "a");
  }

  SECTION("namespace overload agrees with functor overload")
  {
    symbol_tablet symbol_table;
    const namespacet ns{symbol_table};
    const auto result = union_type.find_widest_union_component(ns);
    REQUIRE(result.has_value());
    REQUIRE(result->first.get_name() == "b");
    REQUIRE(result->second == bitst{32});
  }
}
