/*******************************************************************\

Module: Unit tests for goto_functionst::update

Author: Diffblue Ltd.

\*******************************************************************/

/// \file
/// Unit tests for renumbering one body of a goto_functionst

#include <util/exception_utils.h>
#include <util/std_expr.h>

#include <goto-programs/goto_functions.h>

#include <testing-utils/use_catch.h>

SCENARIO(
  "Renumbering one body of a goto_functionst",
  "[core][goto-programs][goto_functions]")
{
  GIVEN("two functions numbered by update()")
  {
    goto_functionst goto_functions;
    goto_programt &first = goto_functions.function_map["first"].body;
    const auto head = first.add(goto_programt::make_skip());
    first.add(goto_programt::make_end_function());
    goto_programt &second = goto_functions.function_map["second"].body;
    second.add(goto_programt::make_skip());
    second.add(goto_programt::make_end_function());
    goto_functions.update();

    WHEN("a loop is added to the first body and only that body is updated")
    {
      const auto back_edge =
        first.insert_after(head, goto_programt::make_goto(head, true_exprt{}));
      goto_functions.update(first);

      THEN("the first body has fresh location numbers above all others")
      {
        REQUIRE(head->location_number == 4);
        REQUIRE(back_edge->location_number == 5);
        REQUIRE(first.instructions.back().location_number == 6);
      }
      THEN("its target numbers, loop numbers and incoming edges are set")
      {
        REQUIRE(head->target_number == 1);
        REQUIRE(back_edge->is_backwards_goto());
        REQUIRE(back_edge->loop_number == 0);
        REQUIRE(head->incoming_edges.size() == 1);
        REQUIRE(head->incoming_edges.count(back_edge) == 1);
      }
      THEN("the second body keeps its numbers")
      {
        REQUIRE(second.instructions.front().location_number == 2);
        REQUIRE(second.instructions.back().location_number == 3);
      }
      THEN("the numbering of the program is valid")
      {
        REQUIRE_NOTHROW(
          goto_functions.validate_numbering(validation_modet::EXCEPTION));
      }
    }
  }

  GIVEN("a body numbered by goto_programt::update() only")
  {
    goto_functionst goto_functions;
    goto_programt &first = goto_functions.function_map["first"].body;
    first.add(goto_programt::make_end_function());
    goto_programt &second = goto_functions.function_map["second"].body;
    second.add(goto_programt::make_end_function());
    first.update();

    WHEN("another body is updated through the goto_functionst")
    {
      goto_functions.update(second);

      THEN("both bodies have location number 0, as the counter was not moved")
      {
        // This is why update(body) requires the other bodies to have been
        // numbered through the same goto_functionst.
        REQUIRE(first.instructions.front().location_number == 0);
        REQUIRE(second.instructions.front().location_number == 0);
        REQUIRE_THROWS_AS(
          goto_functions.validate_numbering(validation_modet::EXCEPTION),
          incorrect_goto_program_exceptiont);
      }
    }
  }
}
