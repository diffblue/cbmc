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

static volatile sig_atomic_t sigusr1_received = 0;

/// Handler of SIGUSR1 that records that the signal was delivered.
static void sigusr1_handler(int sig)
{
  (void)sig; // unused parameter
  sigusr1_received = 1;
}

SCENARIO("run() keeps signals blocked", "[core][util][run]")
{
  GIVEN("A pending signal that the caller blocks")
  {
    // NOLINTNEXTLINE(readability/identifiers)
    struct sigaction act, old_act;
    act.sa_handler = sigusr1_handler;
    act.sa_flags = 0;
    sigemptyset(&act.sa_mask);
    sigaction(SIGUSR1, &act, &old_act);
    sigset_t sigusr1, old_mask;
    sigemptyset(&sigusr1);
    sigaddset(&sigusr1, SIGUSR1);
    sigprocmask(SIG_BLOCK, &sigusr1, &old_mask);
    sigusr1_received = 0;
    raise(SIGUSR1);

    // run() blocks all signals while it creates the child process, and must
    // not unblock them
    const int result = run("true", {"true"});
    std::ostringstream output;
    const int result_with_stream = run("true", {"true"}, "", output, "");
    const bool received = sigusr1_received != 0;

    // discard the pending signal, then restore the signal mask and handler
    signal(SIGUSR1, SIG_IGN);
    sigprocmask(SIG_SETMASK, &old_mask, nullptr);
    sigaction(SIGUSR1, &old_act, nullptr);

    THEN("run() succeeds and the signal is not delivered")
    {
      REQUIRE(result == 0);
      REQUIRE(result_with_stream == 0);
      REQUIRE_FALSE(received);
    }
  }
}
#endif

#ifndef _WIN32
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
