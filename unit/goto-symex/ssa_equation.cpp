/*******************************************************************\

Module: Unit tests for symex_target_equation::validate

Author: Diffblue Ltd.

\*******************************************************************/

#include <util/bitvector_types.h>
#include <util/namespace.h>
#include <util/symbol_table.h>

#include <goto-symex/symex_target_equation.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#include <algorithm>

SCENARIO("Validation of well-formed SSA steps", "[core][goto-symex][validate]")
{
  GIVEN("A program with one function return")
  {
    symbol_tablet symbol_table;
    const typet type1 = signedbv_typet(32);
    const code_typet code_type({}, type1);

    symbolt fun_symbol;
    irep_idt fun_name = "foo";
    fun_symbol.name = fun_name;
    symbol_exprt fun_foo(fun_name, code_type);

    goto_programt goto_program;
    goto_program.add_instruction(END_FUNCTION);
    symex_target_equationt equation(null_message_handler);
    symex_targett::sourcet at_end_function(fun_name, goto_program);
    equation.SSA_steps.emplace_back(
      at_end_function, goto_trace_stept::typet::FUNCTION_RETURN);
    auto &step = equation.SSA_steps.back();
    step.called_function = fun_name;

    WHEN("Called function is in symbol table")
    {
      symbol_table.insert(fun_symbol);
      namespacet ns(symbol_table);

      THEN("The consistency check succeeds")
      {
        REQUIRE_NOTHROW(equation.validate(ns, validation_modet::INVARIANT));
      }
    }

    WHEN("Called function is not in symbol table")
    {
      namespacet ns(symbol_table);

      THEN("The consistency check fails")
      {
        REQUIRE_THROWS_AS(
          equation.validate(ns, validation_modet::EXCEPTION),
          incorrect_goto_program_exceptiont);
      }
    }
  }
}

SCENARIO(
  "Shared writes are added when the first thread is spawned",
  "[core][goto-symex][shared_write]")
{
  goto_programt goto_program;
  goto_program.add_instruction(END_FUNCTION);
  symex_targett::sourcet source("main", goto_program);
  const signedbv_typet int_type{32};
  const ssa_exprt w1{symbol_exprt{"w1", int_type}};
  const ssa_exprt w2{symbol_exprt{"w2", int_type}};
  const ssa_exprt w3{symbol_exprt{"w3", int_type}};
  const ssa_exprt w4{symbol_exprt{"w4", int_type}};
  symex_target_equationt equation(null_message_handler);

  // the kinds of the steps, and the objects of the shared writes
  auto steps = [&equation]()
  {
    std::vector<std::string> result;
    for(const auto &step : equation.SSA_steps)
    {
      if(step.is_shared_write())
        result.push_back(id2string(step.ssa_lhs.get_identifier()));
      else if(step.is_location())
        result.push_back("location");
      else if(step.is_spawn())
        result.push_back("spawn");
      else
        FAIL("unexpected kind of step");
    }
    return result;
  };

  // the shared-write step of the object \p name
  auto shared_write_step =
    [&equation](const irep_idt &name) -> const SSA_stept &
  {
    const auto it = std::find_if(
      equation.SSA_steps.begin(),
      equation.SSA_steps.end(),
      [&name](const SSA_stept &step) {
        return step.is_shared_write() && step.ssa_lhs.get_identifier() == name;
      });
    REQUIRE(it != equation.SSA_steps.end());
    return *it;
  };

  GIVEN("Shared writes between other steps and no thread")
  {
    // one of them guarded and in an atomic section
    const symbol_exprt guard{"g", bool_typet{}};
    equation.location(true_exprt{}, source);
    equation.shared_write(true_exprt{}, w1, 0, source);
    equation.location(true_exprt{}, source);
    equation.shared_write(guard, w2, 3, source);
    equation.shared_write(true_exprt{}, w3, 0, source);
    equation.location(true_exprt{}, source);

    THEN("They are not steps")
    {
      REQUIRE(
        steps() ==
        std::vector<std::string>{"location", "location", "location"});
    }

    WHEN("A thread is spawned and then shared writes are recorded")
    {
      equation.spawn(true_exprt{}, source);
      equation.shared_write(true_exprt{}, w4, 0, source);

      THEN("The earlier ones are where they were recorded, in their order")
      {
        REQUIRE(
          steps() == std::vector<std::string>{
                       "location",
                       "w1",
                       "location",
                       "w2",
                       "w3",
                       "location",
                       "spawn",
                       "w4"});
      }

      THEN("They keep their guards and atomic sections")
      {
        const SSA_stept &step = shared_write_step("w2");
        REQUIRE(step.guard == guard);
        REQUIRE(step.atomic_section_id == 3);
        REQUIRE(shared_write_step("w1").guard == true_exprt{});
        REQUIRE(shared_write_step("w1").atomic_section_id == 0);
      }

      WHEN("Another thread is spawned")
      {
        equation.spawn(true_exprt{}, source);

        THEN("No shared write is added again")
        {
          REQUIRE(
            steps() == std::vector<std::string>{
                         "location",
                         "w1",
                         "location",
                         "w2",
                         "w3",
                         "location",
                         "spawn",
                         "w4",
                         "spawn"});
        }
      }

      WHEN("The equation is cleared and a shared write is recorded")
      {
        equation.clear();
        equation.shared_write(true_exprt{}, w1, 0, source);

        THEN("It is kept aside until the next spawn")
        {
          REQUIRE(steps().empty());
          equation.spawn(true_exprt{}, source);
          REQUIRE(steps() == std::vector<std::string>{"w1", "spawn"});
        }
      }
    }
  }

  GIVEN("A shared write as the first step")
  {
    equation.shared_write(true_exprt{}, w1, 0, source);
    equation.spawn(true_exprt{}, source);

    THEN("It comes first, before the spawn")
    {
      REQUIRE(steps() == std::vector<std::string>{"w1", "spawn"});
    }
  }
}
