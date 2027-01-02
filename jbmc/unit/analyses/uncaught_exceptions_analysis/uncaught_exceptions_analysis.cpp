/*******************************************************************\

Module: Unit tests for the uncaught exceptions analysis of Java programs

Author: Kiro

\*******************************************************************/

/// \file
/// Unit tests for the uncaught exceptions analysis of Java programs: which
/// exceptions may leave each method, given the handlers around the throws
/// and calls, and the dispatch code that remove_exceptions adds after calls

#include <java-testing-utils/load_java_class.h>

#include <util/expr_util.h>
#include <util/symbol_table.h>

#include <goto-programs/class_hierarchy.h>
#include <goto-programs/goto_model.h>

#include <analyses/uncaught_exceptions_analysis.h>
#include <java_bytecode/remove_exceptions.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

/// The exceptions that the analysis finds may leave the method \p method of
/// class UncaughtExceptions
static std::set<irep_idt> escaping(
  const uncaught_exceptions_analysist::exceptions_mapt &exceptions_map,
  const std::string &method)
{
  return exceptions_map.at("java::UncaughtExceptions." + method);
}

/// Whether \p expr is the in-flight exception of the exception lowering
static bool is_inflight_exception(const exprt &expr)
{
  return expr.id() == ID_symbol &&
         to_symbol_expr(expr).identifier() == INFLIGHT_EXCEPTION_VARIABLE_NAME;
}

/// Whether an instruction of \p goto_program reads the in-flight exception,
/// as the dispatch that remove_exceptions adds after a call does
static bool reads_inflight_exception(const goto_programt &goto_program)
{
  for(const auto &instruction : goto_program.instructions)
  {
    if(
      has_subexpr(instruction.code(), is_inflight_exception) ||
      (instruction.has_condition() &&
       has_subexpr(instruction.condition(), is_inflight_exception)))
    {
      return true;
    }
  }
  return false;
}

SCENARIO(
  "uncaught_exceptions_analysis_java",
  "[core][analyses][uncaught_exceptions_analysis]")
{
  GIVEN("Methods that throw, catch and rethrow exceptions")
  {
    goto_modelt goto_model = load_goto_model_from_java_class(
      "UncaughtExceptions", "./analyses/uncaught_exceptions_analysis");
    const namespacet ns{goto_model.symbol_table};
    const irep_idt test_exception = "java::TestException";
    const irep_idt other_exception = "java::OtherException";
    const irep_idt &unknown =
      uncaught_exceptions_domaint::unknown_java_exception();
    const std::set<irep_idt> none;

    WHEN("The analysis runs")
    {
      uncaught_exceptions_analysist::exceptions_mapt exceptions_map;
      uncaught_exceptions(goto_model.goto_functions, ns, exceptions_map);

      THEN("A thrown object is identified by the class it is allocated with")
      {
        REQUIRE(
          escaping(exceptions_map, "throws_test:()V") ==
          std::set<irep_idt>{test_exception});
      }
      THEN("A handler removes the exceptions it catches, also subclasses")
      {
        REQUIRE(escaping(exceptions_map, "catches_its_exception:()V") == none);
        REQUIRE(
          escaping(exceptions_map, "catches_with_superclass:()V") == none);
        REQUIRE(escaping(exceptions_map, "nested_try_blocks:(Z)V") == none);
      }
      THEN("A handler of a subclass does not catch the superclass")
      {
        REQUIRE(
          escaping(exceptions_map, "catches_with_subclass_only:()V") ==
          std::set<irep_idt>{test_exception});
      }
      THEN("A handler does not catch exceptions thrown outside its try block")
      {
        REQUIRE(
          escaping(exceptions_map, "throws_before_try:(Z)V") ==
          std::set<irep_idt>{test_exception});
        REQUIRE(
          escaping(exceptions_map, "throws_after_try:(Z)V") ==
          std::set<irep_idt>{test_exception});
        REQUIRE(
          escaping(exceptions_map, "throws_in_handler:()V") ==
          std::set<irep_idt>{other_exception});
      }
      THEN("A finally block rethrows the exceptions it catches")
      {
        REQUIRE(
          escaping(exceptions_map, "finally_rethrows:()V") ==
          std::set<irep_idt>{test_exception});
        REQUIRE(
          escaping(exceptions_map, "catches_rethrown_exception:()V") == none);
        REQUIRE(
          escaping(exceptions_map, "finally_catches:(Z)V") ==
          std::set<irep_idt>{other_exception});
        REQUIRE(
          escaping(
            exceptions_map,
            "catch_any_returns:(Ljava/lang/RuntimeException;)V") == none);
        REQUIRE(
          escaping(exceptions_map, "rethrows_saved_exception:(I)V") ==
          std::set<irep_idt>{test_exception});
      }
      THEN("Only a catch-any handler catches an object of unknown class")
      {
        REQUIRE(
          escaping(
            exceptions_map,
            "throws_parameter:(Ljava/lang/RuntimeException;)V") ==
          std::set<irep_idt>{unknown});
        REQUIRE(
          escaping(
            exceptions_map,
            "catches_parameter:(Ljava/lang/RuntimeException;)V") ==
          std::set<irep_idt>{unknown});
      }
      THEN("The static type of a thrown reference does not bound its class")
      {
        // JBMC gives the stack slot of `b ? new TestException() : new
        // OtherException()` the type TestException
        REQUIRE(
          escaping(exceptions_map, "catches_one_of_two:(Z)V") ==
          std::set<irep_idt>{other_exception});
      }
      THEN("A handler catches the subclasses that the class hierarchy knows")
      {
        // java.lang.RuntimeException is not on the class path, so its stub
        // has no superclass, and the instanceof check of the dispatch does
        // not find TestException to be an Exception either
        REQUIRE(
          escaping(exceptions_map, "catches_with_unknown_superclass:()V") ==
          std::set<irep_idt>{test_exception});
      }
    }

    WHEN("The analysis runs with a given class hierarchy")
    {
      const class_hierarchyt class_hierarchy{goto_model.symbol_table};
      uncaught_exceptions_analysist::exceptions_mapt exceptions_map;
      uncaught_exceptions(
        goto_model.goto_functions, ns, class_hierarchy, exceptions_map);

      THEN("It decides with that class hierarchy which handlers catch")
      {
        REQUIRE(
          escaping(exceptions_map, "catches_with_superclass:()V") == none);
        REQUIRE(
          escaping(exceptions_map, "catches_with_subclass_only:()V") ==
          std::set<irep_idt>{test_exception});
      }
    }

    WHEN("remove_exceptions lowers the exceptions")
    {
      const class_hierarchyt class_hierarchy{goto_model.symbol_table};
      remove_exceptions(goto_model, class_hierarchy, null_message_handler);
      const auto &function_map = goto_model.goto_functions.function_map;

      THEN("No dispatch follows a call of a method no exception leaves")
      {
        REQUIRE_FALSE(reads_inflight_exception(
          function_map.at("java::UncaughtExceptions.calls_catching_methods:()V")
            .body));
      }
      THEN("A dispatch follows a call of a method an exception may leave")
      {
        REQUIRE(reads_inflight_exception(
          function_map.at("java::UncaughtExceptions.calls_throwing_method:()V")
            .body));
      }
    }
  }
}
