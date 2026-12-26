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
SCENARIO("run() of a shell script without #! line", "[core][util][run]")
{
  GIVEN("An executable file of shell commands that does not start with #!")
  {
    temporary_filet script("script", ".sh");
    {
      std::ofstream out{script()};
      out << "echo \"$1\"\n";
    }
    REQUIRE(run("chmod", {"chmod", "u+x", script()}) == 0);

    THEN("run executes it with /bin/sh, as execvp does")
    {
      temporary_filet output("output", ".txt");
      REQUIRE(run(script(), {script(), "argument"}, "", output(), "") == 0);
      std::ifstream in{output()};
      std::string line;
      REQUIRE(std::getline(in, line));
      REQUIRE(line == "argument");
    }
  }
}
#endif
