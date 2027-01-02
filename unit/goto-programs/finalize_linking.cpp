/*******************************************************************\

Module: Unit tests for finalize_linking

Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/link_goto_model.h>

#include <testing-utils/use_catch.h>

TEST_CASE(
  "finalize_linking uses the types that the symbol table has",
  "[core][goto-programs][finalize_linking]")
{
  const signedbv_typet int_type{32};
  code_typet::parametert parameter{int_type};
  parameter.set_identifier("f::x");
  parameter.set_base_name("x");

  // the type that linking gave f in the end
  const code_typet final_type{{parameter}, int_type};
  // the type of an earlier update of f, as recorded by one link step
  const code_typet earlier_type{{parameter}, empty_typet{}};

  goto_modelt goto_model;
  goto_model.symbol_table.insert(symbolt{"f", final_type, ID_C});
  goto_model.symbol_table.insert(
    symbolt{"main", code_typet{{}, empty_typet{}}, ID_C});

  source_locationt source_location;
  source_location.set_file("main.c");
  symbol_exprt function{"f", earlier_type};
  function.add_source_location() = source_location;

  goto_programt &body = goto_model.goto_functions.function_map["main"].body;
  body.add(goto_programt::make_function_call(
    code_function_callt{function, {from_integer(1, int_type)}}));
  body.add(goto_programt::make_end_function());

  replace_symbolt::expr_mapt type_updates;
  type_updates.emplace("f", symbol_exprt{"f", earlier_type});

  finalize_linking(goto_model, type_updates);

  REQUIRE(body.instructions.front().call_function().type() == final_type);
}
