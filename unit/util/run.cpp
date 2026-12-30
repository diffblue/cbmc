/*******************************************************************\

Module: Unit test for run.h/run.cpp

Author: Michael Tautschnig

\*******************************************************************/

#include <testing-utils/use_catch.h>

#include <util/run.h>
#include <util/tempfile.h>

#include <fstream>

SCENARIO("shell_quote() escaping", "[core][util][run]")
{
#ifdef _WIN32
  REQUIRE(shell_quote("foo.bar") == "foo.bar");
  REQUIRE(shell_quote("foo&bar") == "\"foo&bar\"");
  REQUIRE(shell_quote("foo(bar)") == "\"foo(bar)\"");
  REQUIRE(shell_quote("foo\"bar") == "\"foo\"\"bar\"");
#else
  REQUIRE(shell_quote("foo.bar") == "foo.bar");
  REQUIRE(shell_quote("foo/bar") == "foo/bar");
  REQUIRE(shell_quote("--foo") == "--foo");
  REQUIRE(shell_quote("") == "''");
  REQUIRE(shell_quote("foo\nbar") == "'foo\nbar'");
  REQUIRE(shell_quote("foo(bar)") == "'foo(bar)'");
  REQUIRE(shell_quote("foo'bar") == "'foo'\\'''bar'");
#endif
}

SCENARIO("run() error reporting", "[core][util][run]")
{
  GIVEN("A command invoking a non-existent executable")
  {
    temporary_filet tmp_stderr("tmp.txt", "");

    int result =
      run("no-such-binary", {"no-such-binary"}, "", "", tmp_stderr());

    THEN("run returns a non-zero exit code")
    {
      REQUIRE(result != 0);
    }
    THEN("run provides an error message")
    {
      std::ifstream read_output{tmp_stderr()};
      std::string line;
      REQUIRE(std::getline(read_output, line));
#ifdef _WIN32
      // strip terminating \r
      REQUIRE(
        Catch::trim(line) == "The system cannot find the file specified.");
#else
      REQUIRE(
        line == "execvp no-such-binary failed: No such file or directory");
#endif
    }
  }
}

#ifndef _WIN32
#  include <csignal>
#  include <sstream>

SCENARIO("run() reports termination by a signal", "[core][util][run]")
{
  GIVEN("A command that is terminated by SIGKILL")
  {
    const std::vector<std::string> argv{"/bin/sh", "-c", "kill -s KILL $$"};

    THEN("run() returns 128 plus the signal number, as shells do")
    {
      REQUIRE(run(argv[0], argv) == 128 + SIGKILL);
      std::ostringstream output;
      REQUIRE(run(argv[0], argv, "", output, "") == 128 + SIGKILL);
    }
  }

  GIVEN("A command that exits with status 3")
  {
    const std::vector<std::string> argv{"/bin/sh", "-c", "exit 3"};

    THEN("run() returns the exit status")
    {
      REQUIRE(run(argv[0], argv) == 3);
      std::ostringstream output;
      REQUIRE(run(argv[0], argv, "", output, "") == 3);
    }
  }
}
#endif
