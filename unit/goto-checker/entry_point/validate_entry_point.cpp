/*******************************************************************\

Module: Unit tests for the entry-point check of the symex checkers

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// The checkers that start symbolic execution reject a program without
/// entry point. The cbmc front end already checks this, so only library users
/// reach these checks.

#include <util/exception_utils.h>
#include <util/message.h>
#include <util/options.h>
#include <util/ui_message.h>

#include <goto-programs/goto_model.h>

#include <goto-checker/multi_path_symex_only_checker.h>
#include <goto-checker/properties.h>
#include <goto-checker/single_loop_incremental_symex_checker.h>
#include <goto-checker/single_path_symex_only_checker.h>
#include <testing-utils/use_catch.h>

TEST_CASE(
  "Symex checkers reject a program without entry point",
  "[core][goto-checker][entry_point]")
{
  goto_modelt goto_model;
  optionst options;
  options.set_option("exploration-strategy", "lifo");
  null_message_handlert null_message_handler;
  ui_message_handlert ui_message_handler{null_message_handler};
  propertiest properties;

  SECTION("multi_path_symex_only_checkert")
  {
    multi_path_symex_only_checkert checker{
      options, ui_message_handler, goto_model};
    REQUIRE_THROWS_AS(checker(properties), invalid_input_exceptiont);
  }

  SECTION("single_path_symex_only_checkert")
  {
    single_path_symex_only_checkert checker{
      options, ui_message_handler, goto_model};
    REQUIRE_THROWS_AS(checker(properties), invalid_input_exceptiont);
  }

  SECTION("single_loop_incremental_symex_checkert")
  {
    single_loop_incremental_symex_checkert checker{
      options, ui_message_handler, goto_model};
    REQUIRE_THROWS_AS(checker(properties), invalid_input_exceptiont);
  }
}
