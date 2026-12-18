/*******************************************************************\

Module: Unit tests for symex_target_equation::validate

Author: Diffblue Ltd.

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/namespace.h>
#include <util/symbol_table.h>

#include <goto-symex/symex_target_equation.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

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
        result.push_back("other");
    }
    return result;
  };

  GIVEN("Shared writes between other steps and no thread")
  {
    equation.location(true_exprt{}, source);
    equation.shared_write(true_exprt{}, w1, 0, source);
    equation.location(true_exprt{}, source);
    equation.shared_write(true_exprt{}, w2, 0, source);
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

SCENARIO(
  "Deferred initialisations are added when the first thread is spawned",
  "[core][goto-symex][shared_write]")
{
  goto_programt goto_program;
  goto_program.add_instruction(END_FUNCTION);
  symex_targett::sourcet source("main", goto_program);
  const signedbv_typet int_type{32};
  const ssa_exprt w1{symbol_exprt{"w1", int_type}};
  const ssa_exprt w2{symbol_exprt{"w2", int_type}};
  const ssa_exprt o{symbol_exprt{"o", int_type}};
  ssa_exprt o1 = o;
  o1.set_level_2(1);
  ssa_exprt o2 = o;
  o2.set_level_2(2);
  const exprt zero = from_integer(0, int_type);
  symex_target_equationt equation(null_message_handler);

  // the kinds of the steps, with their objects or left-hand sides
  auto steps = [&equation]()
  {
    std::vector<std::string> result;
    for(const auto &step : equation.SSA_steps)
    {
      if(step.is_shared_write())
        result.push_back("write " + id2string(step.ssa_lhs.get_identifier()));
      else if(step.is_assignment())
        result.push_back("assign " + id2string(step.ssa_lhs.get_identifier()));
      else if(step.is_location())
        result.push_back("location");
      else if(step.is_spawn())
        result.push_back("spawn");
      else
        result.push_back("other");
    }
    return result;
  };

  GIVEN("An initialisation recorded between shared writes at one position")
  {
    equation.location(true_exprt{}, source);
    equation.shared_write(true_exprt{}, w1, 0, source);
    equation.deferred_initialisation(
      true_exprt{}, o, symex_targett::assignment_typet::HIDDEN, source);
    equation.shared_write(true_exprt{}, w2, 0, source);
    equation.location(true_exprt{}, source);

    THEN("It is recorded, and has no steps")
    {
      REQUIRE(equation.get_deferred_initialisations().size() == 1);
      REQUIRE(equation.get_deferred_initialisations().front().position == 1);
      REQUIRE(steps() == std::vector<std::string>{"location", "location"});
    }

    WHEN("Its steps are added and a thread is spawned")
    {
      const auto initialisation =
        equation.get_deferred_initialisations().front();
      equation.deferred_initialisation_step(initialisation, o1, zero);
      equation.deferred_initialisation_step(initialisation, o2, zero);
      equation.spawn(true_exprt{}, source);

      THEN("They are where it was recorded, among the shared writes")
      {
        REQUIRE(
          steps() == std::vector<std::string>{
                       "location",
                       "write w1",
                       "write " + id2string(o1.get_identifier()),
                       "assign " + id2string(o1.get_identifier()),
                       "write " + id2string(o2.get_identifier()),
                       "assign " + id2string(o2.get_identifier()),
                       "write w2",
                       "location",
                       "spawn"});
        REQUIRE(equation.get_deferred_initialisations().empty());
      }
    }

    WHEN("A thread is spawned without its steps")
    {
      equation.spawn(true_exprt{}, source);

      THEN("Only the shared writes are added")
      {
        REQUIRE(
          steps() ==
          std::vector<std::string>{
            "location", "write w1", "write w2", "location", "spawn"});
      }
    }
  }
}
