/*******************************************************************\

Module: rename_symbolt unit tests

Author: Michael Tautschnig

\*******************************************************************/

#include <util/c_types.h>
#include <util/rename_symbol.h>
#include <util/std_expr.h>

#include <testing-utils/use_catch.h>

TEST_CASE(
  "Rename symbols in the clauses of a contract",
  "[core][util][rename_symbol]")
{
  rename_symbolt r;
  r.insert_expr("a", "a$link1");

  // a contract with just one clause, which mentions the symbol
  for(const irep_idt &clause : code_with_contract_typet::clause_ids())
  {
    code_with_contract_typet contract{{}, empty_typet{}};
    static_cast<exprt &>(contract.add(clause))
      .add_to_operands(symbol_exprt{"a", typet{"some_type"}});

    REQUIRE(!r(contract));
    REQUIRE(
      static_cast<const exprt &>(contract.find(clause)).operands().front() ==
      symbol_exprt{"a$link1", typet{"some_type"}});
  }
}
