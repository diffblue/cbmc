/*******************************************************************\

Module: Unit tests for namespacet

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for namespacet::smallest_unused_suffix

#include <util/fresh_symbol.h>
#include <util/namespace.h>
#include <util/std_types.h>
#include <util/symbol_table.h>

#include <testing-utils/use_catch.h>

static void add_symbol(symbol_tablet &symbol_table, const irep_idt &name)
{
  symbolt symbol;
  symbol.name = name;
  symbol_table.insert(std::move(symbol));
}

TEST_CASE(
  "smallest_unused_suffix avoids the names in all symbol tables",
  "[core][utils][namespace]")
{
  // On its own, table1 yields 1 and table2 yields 0, but table2 holds x1.
  symbol_tablet table1;
  symbol_tablet table2;
  add_symbol(table1, "x0");
  add_symbol(table2, "x1");

  SECTION("namespacet")
  {
    REQUIRE(namespacet{table1, table2}.smallest_unused_suffix("x") == 2);
    REQUIRE(namespacet{table2, table1}.smallest_unused_suffix("x") == 2);
  }

  SECTION("multi_namespacet")
  {
    multi_namespacet ns{table1};
    ns.add(table2);
    REQUIRE(ns.smallest_unused_suffix("x") == 2);
  }
}

TEST_CASE(
  "get_fresh_aux_symbol into one of two symbol tables",
  "[core][utils][namespace]")
{
  cbmc_invariants_should_throwt invariants_throw_in_this_scope;

  // The namespace covers both tables, the symbols go into inner. Without
  // taking both tables into account, the second symbol would again be named
  // A$1 and its insertion would fail.
  symbol_tablet outer;
  symbol_tablet inner;
  add_symbol(outer, "A");
  add_symbol(outer, "A$0");
  const namespacet ns{outer, inner};

  for(const char *expected : {"A$1", "A$2", "A$3"})
  {
    const symbolt &symbol = get_fresh_aux_symbol(
      bool_typet{}, "", "A", source_locationt{}, ID_C, ns, inner);
    REQUIRE(id2string(symbol.name) == expected);
  }
}

TEST_CASE(
  "smallest_unused_suffix avoids names that another table's search passed",
  "[core][utils][namespace]")
{
  // The search in table2 continues at 6, which table1 holds.
  symbol_tablet table1;
  symbol_tablet table2;
  add_symbol(table1, "x6");
  for(std::size_t i = 0; i < 6; ++i)
    REQUIRE(table2.next_unused_suffix("x") == i);

  const std::size_t suffix =
    namespacet{table1, table2}.smallest_unused_suffix("x");
  REQUIRE(!table1.has_symbol("x" + std::to_string(suffix)));
  REQUIRE(!table2.has_symbol("x" + std::to_string(suffix)));
}
