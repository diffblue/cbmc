/*******************************************************************\

Module: Unit tests for source_locationt

Author: Diffblue Ltd.

\*******************************************************************/

#include <util/cprover_prefix.h>
#include <util/source_location.h>

#include <testing-utils/use_catch.h>

TEST_CASE(
  "built_in_library_entry recognises library entries only",
  "[core][util][source_location]")
{
  REQUIRE(
    source_locationt::built_in_library_entry("<builtin-library-malloc>") ==
    "malloc");
  const std::string contracts_library_file =
    "<builtin-library-" CPROVER_PREFIX "contracts_library>";
  REQUIRE(
    source_locationt::built_in_library_entry(contracts_library_file) ==
    CPROVER_PREFIX "contracts_library");

  // other built-in code
  REQUIRE(!source_locationt::built_in_library_entry("<builtin-library>"));
  REQUIRE(!source_locationt::built_in_library_entry("<built-in-library>"));
  REQUIRE(!source_locationt::built_in_library_entry("<built-in-additions>"));
  REQUIRE(!source_locationt::built_in_library_entry(
    "<builtin-architecture-strings>"));

  // malformed or not built in
  REQUIRE(!source_locationt::built_in_library_entry("<builtin-library->"));
  REQUIRE(!source_locationt::built_in_library_entry("<builtin-library-malloc"));
  REQUIRE(!source_locationt::built_in_library_entry("main.c"));
  REQUIRE(!source_locationt::built_in_library_entry(""));
}

TEST_CASE(
  "is_built_in_library checks the file of a location",
  "[core][util][source_location]")
{
  source_locationt location;
  REQUIRE(!location.is_built_in_library());

  location.set_file("<builtin-library-memset>");
  REQUIRE(location.is_built_in_library());
  REQUIRE(location.is_built_in());

  location.set_file("<built-in-library>");
  REQUIRE(!location.is_built_in_library());
  REQUIRE(location.is_built_in());
}
