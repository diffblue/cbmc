/*******************************************************************\

Module: Unit tests for signal_catcher.h/signal_catcher.cpp

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for the SIGTERM handler. Each test forks the processes that
/// receive signals, so that the unit test process itself is not terminated.

#include <util/signal_catcher.h>

#include <testing-utils/use_catch.h>

#ifndef _WIN32
#  include <sys/wait.h>

#  include <csignal>
#  include <cstdlib>
#  include <optional>
#  include <unistd.h>

/// Wait up to ten seconds for child process \p pid to terminate; kill it with
/// SIGKILL if it does not terminate in time.
/// \return the status reported by waitpid, or an empty optional if \p pid did
///   not terminate in time
static std::optional<int> wait_for_child(pid_t pid)
{
  // never pass 0 or -1 to waitpid or kill, they denote groups of processes
  if(pid <= 0)
    return {};
  for(int i = 0; i < 1000; ++i)
  {
    int status;
    if(waitpid(pid, &status, WNOHANG) == pid)
      return status;
    usleep(10000);
  }
  kill(pid, SIGKILL);
  int status;
  waitpid(pid, &status, 0);
  return {};
}

/// \return true if \p status, as reported by waitpid, is that of a process
///   that was terminated by signal \p sig
static bool terminated_by(const std::optional<int> &status, int sig)
{
  return status.has_value() && WIFSIGNALED(*status) && WTERMSIG(*status) == sig;
}

/// Fork a child process that waits for a signal, with the default action of
/// SIGTERM and signal mask \p mask. It terminates itself after 30 seconds.
static pid_t fork_waiting_child(const sigset_t &mask)
{
  const pid_t pid = fork();
  if(pid == 0)
  {
    signal(SIGTERM, SIG_DFL);
    alarm(30);
    sigprocmask(SIG_SETMASK, &mask, nullptr);
    while(true)
      pause();
  }
  return pid;
}

/// Called by exit(), but not by the default action of a signal.
static void exit_handler()
{
  _exit(42);
}

TEST_CASE(
  "signal_catcher terminates the process with the signal",
  "[core][util][signal_catcher]")
{
  const pid_t pid = fork();
  if(pid == 0)
  {
    install_signal_catcher();
    // The handler must not call exit(): that runs atexit handlers and static
    // destructors, which deadlock when the signal interrupted malloc or free.
    std::atexit(exit_handler);
    raise(SIGTERM);
    _exit(0);
  }
  REQUIRE(pid != -1);
  const auto status = wait_for_child(pid);
  // exit status 42 means that the handler called exit()
  REQUIRE(terminated_by(status, SIGTERM));
}

TEST_CASE(
  "signal_catcher forwards the signal to the registered child",
  "[core][util][signal_catcher]")
{
  // Block SIGTERM until each child process has set up its signal handling.
  sigset_t sigterm, old_mask;
  sigemptyset(&sigterm);
  sigaddset(&sigterm, SIGTERM);
  sigprocmask(SIG_BLOCK, &sigterm, &old_mask);

  const pid_t registered = fork_waiting_child(old_mask);
  const pid_t catcher = fork();
  if(catcher == 0)
  {
    install_signal_catcher();
    alarm(30);
    if(registered > 0)
      register_child(registered);
    sigprocmask(SIG_SETMASK, &old_mask, nullptr);
    raise(SIGTERM);
    _exit(0);
  }
  sigprocmask(SIG_SETMASK, &old_mask, nullptr);

  const auto catcher_status = wait_for_child(catcher);
  const auto registered_status = wait_for_child(registered);

  REQUIRE(registered != -1);
  REQUIRE(catcher != -1);
  REQUIRE(terminated_by(catcher_status, SIGTERM));
  REQUIRE(terminated_by(registered_status, SIGTERM));
}
#endif
