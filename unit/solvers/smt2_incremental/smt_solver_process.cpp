/*******************************************************************\

Module: Unit tests for receiving responses from an SMT solver process

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for receiving responses from an SMT solver process

#include <util/exception_utils.h>
#include <util/mp_arith.h> // IWYU pragma: keep
#include <util/tempfile.h>

#include <solvers/smt2_incremental/ast/smt_commands.h>
#include <solvers/smt2_incremental/ast/smt_responses.h>
#include <solvers/smt2_incremental/ast/smt_terms.h>
#include <solvers/smt2_incremental/smt_solver_process.h>
#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#include <fstream>

#ifndef _WIN32
// The fake solvers below are shell scripts.

/// Runs the shell script \p script as SMT solver, sends it the command
/// `(get-value (x))` and returns the solver's response to it.
static smt_responset receive_response_of_fake_solver(const std::string &script)
{
  temporary_filet script_file{"smt_solver_process", ".sh"};
  std::ofstream{script_file()} << script;
  smt_piped_solver_processt solver{
    "/bin/sh " + script_file(), null_message_handler, nullptr};
  const smt_identifier_termt x{"x", smt_bit_vector_sortt{8}};
  solver.send(smt_get_value_commandt{x});
  return solver.receive_response({{"x", x}});
}

TEST_CASE(
  "Receiving a response that the solver writes in two parts",
  "[core][smt2_incremental]")
{
  // The solver waits before writing the second part of its response, so that
  // the first part is received on its own. (Where `sleep` does not accept a
  // fraction of a second, the parts may arrive together and the test passes
  // without testing much.)
  SECTION("Response split within a value")
  {
    const smt_responset response = receive_response_of_fake_solver(
      "read -r command\n"
      "printf '((x #b0101'\n"
      "sleep 0.2 2>/dev/null\n"
      "printf '1010))\\n'\n");
    const smt_responset expected =
      smt_get_value_responset{{smt_get_value_responset::valuation_pairt{
        smt_identifier_termt{"x", smt_bit_vector_sortt{8}},
        smt_bit_vector_constant_termt{0x5A, 8}}}};
    REQUIRE(response.pretty() == expected.pretty());
  }
  SECTION("Response split within a symbol")
  {
    const smt_responset response = receive_response_of_fake_solver(
      "read -r command\n"
      "printf 'sa'\n"
      "sleep 0.2 2>/dev/null\n"
      "printf 't\\n'\n");
    const smt_responset expected = smt_check_sat_responset{smt_sat_responset{}};
    REQUIRE(response.pretty() == expected.pretty());
  }
  SECTION("Response split within a string literal containing a parenthesis")
  {
    const smt_responset response = receive_response_of_fake_solver(
      "read -r command\n"
      "printf '(error \"a)'\n"
      "sleep 0.2 2>/dev/null\n"
      "printf ' b\")\\n'\n");
    const smt_responset expected = smt_error_responset{"a) b"};
    REQUIRE(response.pretty() == expected.pretty());
  }
}

TEST_CASE(
  "Receiving a response from a solver that terminates before completing it",
  "[core][smt2_incremental]")
{
  REQUIRE_THROWS_AS(
    receive_response_of_fake_solver("read -r command\n"
                                    "printf '((x #b0101'\n"),
    deserialization_exceptiont);
}
#endif
