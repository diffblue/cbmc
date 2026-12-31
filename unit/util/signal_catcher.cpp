/*******************************************************************\

Module: Unit tests for signal_catcher.h/signal_catcher.cpp

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Unit tests for the SIGTERM handler, and for the termination of the sub
/// process of a piped_processt when its parent is terminated. Each test forks
/// the processes that receive signals, so that the unit test process itself is
/// not terminated.

#include <util/signal_catcher.h>

#include <testing-utils/message.h>
#include <testing-utils/use_catch.h>

#ifndef _WIN32
#  include <util/piped_process.h>
#  include <util/string2int.h>
#  include <util/string_utils.h>
#  include <util/tempfile.h>

#  include <sys/wait.h>

#  include <csignal>
#  include <cstdlib>
#  include <fcntl.h>
#  include <filesystem>
#  include <fstream>
#  include <optional>
#  include <string>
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

/// Fork a child process that reports whether it has been sent SIGTERM. The
/// caller must have blocked SIGTERM, which the child process keeps blocked.
/// The child waits until all write ends of the pipe \p go are closed, then
/// writes 'P' to the write end of the pipe \p report if SIGTERM is pending,
/// and 'N' otherwise, and exits. It closes its copy of the write end of \p go,
/// unless that is -1. It terminates itself after 30 seconds.
static pid_t fork_reporting_child(const int go[2], const int report[2])
{
  const pid_t pid = fork();
  if(pid == 0)
  {
    alarm(30);
    if(go[1] != -1)
      close(go[1]);
    char byte;
    while(read(go[0], &byte, 1) > 0)
    {
    }
    sigset_t pending;
    sigemptyset(&pending);
    sigpending(&pending);
    const char result = sigismember(&pending, SIGTERM) == 1 ? 'P' : 'N';
    _exit(write(report[1], &result, 1) == 1 ? 0 : 1);
  }
  return pid;
}

/// Read the report of a process forked by \ref fork_reporting_child from the
/// read end of the pipe \p report, and close the pipe.
/// \return 'P', 'N', or 0 if the process terminated without a report
static char read_report(const int report[2])
{
  char result = 0;
  if(read(report[0], &result, 1) != 1)
    result = 0;
  close(report[0]);
  return result;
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
  "signal_catcher forwards the signal to registered children",
  "[core][util][signal_catcher]")
{
  int go[2], registered_report[2], unregistered_report[2];
  REQUIRE(pipe(go) == 0);
  REQUIRE(pipe(registered_report) == 0);
  REQUIRE(pipe(unregistered_report) == 0);

  // Block SIGTERM, which the children forked by the catcher keep blocked.
  sigset_t sigterm, old_mask;
  sigemptyset(&sigterm);
  sigaddset(&sigterm, SIGTERM);
  sigprocmask(SIG_BLOCK, &sigterm, &old_mask);

  const pid_t catcher = fork();
  if(catcher == 0)
  {
    alarm(30);
    close(go[1]);
    go[1] = -1;
    install_signal_catcher();
    const pid_t registered = fork_reporting_child(go, registered_report);
    const pid_t unregistered = fork_reporting_child(go, unregistered_report);
    if(registered > 0 && unregistered > 0)
    {
      register_child(registered);
      register_child(unregistered);
      unregister_child(unregistered);
      sigprocmask(SIG_SETMASK, &old_mask, nullptr);
      raise(SIGTERM);
    }
    _exit(1);
  }
  sigprocmask(SIG_SETMASK, &old_mask, nullptr);
  close(registered_report[1]);
  close(unregistered_report[1]);

  const auto catcher_status = wait_for_child(catcher);
  // The catcher has sent all its signals: let its children report.
  close(go[1]);
  const char registered_result = read_report(registered_report);
  const char unregistered_result = read_report(unregistered_report);
  close(go[0]);

  REQUIRE(catcher != -1);
  REQUIRE(terminated_by(catcher_status, SIGTERM));
  REQUIRE(registered_result == 'P');
  REQUIRE(unregistered_result == 'N');
}

TEST_CASE(
  "signal_catcher does not signal registered processes that are not its "
  "children",
  "[core][util][signal_catcher]")
{
  // run() unregisters its child only after reaping it. In between, the
  // process id of the child may belong to an unrelated process, such as
  // `other`, which is not a child of the catcher.
  int go[2], report[2];
  REQUIRE(pipe(go) == 0);
  REQUIRE(pipe(report) == 0);

  sigset_t sigterm, old_mask;
  sigemptyset(&sigterm);
  sigaddset(&sigterm, SIGTERM);
  sigprocmask(SIG_BLOCK, &sigterm, &old_mask);

  const pid_t other = fork_reporting_child(go, report);
  const pid_t catcher = fork();
  if(catcher == 0)
  {
    alarm(30);
    install_signal_catcher();
    if(other > 0)
    {
      register_child(other);
      sigprocmask(SIG_SETMASK, &old_mask, nullptr);
      raise(SIGTERM);
    }
    _exit(1);
  }
  sigprocmask(SIG_SETMASK, &old_mask, nullptr);
  close(report[1]);

  const auto catcher_status = wait_for_child(catcher);
  close(go[1]);
  const char other_result = read_report(report);
  close(go[0]);
  const auto other_status = wait_for_child(other);

  REQUIRE(other != -1);
  REQUIRE(catcher != -1);
  REQUIRE(terminated_by(catcher_status, SIGTERM));
  REQUIRE(other_result == 'N');
  REQUIRE(other_status.has_value());
  REQUIRE(WIFEXITED(*other_status));
}

TEST_CASE(
  "signal_catcher removes the temporary files of the process",
  "[core][util][signal_catcher]")
{
  int report[2];
  REQUIRE(pipe(report) == 0);
  const pid_t catcher = fork();
  if(catcher == 0)
  {
    // Create a temporary file, report its name, and receive SIGTERM.
    close(report[0]);
    alarm(30);
    install_signal_catcher();
    temporary_filet file{"signal_catcher_test", ".tmp"};
    const std::string name = file();
    if(
      write(report[1], name.c_str(), name.size()) ==
      static_cast<ssize_t>(name.size()))
    {
      close(report[1]);
      raise(SIGTERM);
    }
    _exit(1);
  }
  close(report[1]);
  std::string name;
  char buffer[256];
  ssize_t bytes_read;
  while((bytes_read = read(report[0], buffer, sizeof(buffer))) > 0)
    name.append(buffer, bytes_read);
  close(report[0]);
  const auto status = wait_for_child(catcher);
  const bool exists = !name.empty() && std::filesystem::exists(name);
  if(exists)
    std::filesystem::remove(name);

  REQUIRE(catcher != -1);
  REQUIRE(terminated_by(status, SIGTERM));
  REQUIRE_FALSE(name.empty());
  REQUIRE_FALSE(exists);
}

TEST_CASE(
  "signal_catcher does not remove the temporary files of the parent process",
  "[core][util][signal_catcher]")
{
  temporary_filet file{"signal_catcher_test", ".tmp"};
  const pid_t child = fork();
  if(child == 0)
  {
    // This process inherits the registration of the file.
    alarm(30);
    install_signal_catcher();
    raise(SIGTERM);
    _exit(1);
  }
  const auto status = wait_for_child(child);

  REQUIRE(child != -1);
  REQUIRE(terminated_by(status, SIGTERM));
  REQUIRE(std::filesystem::exists(file()));
}

/// \return true if process \p pid exists and, on Linux, is not a zombie
static bool process_is_running(pid_t pid)
{
  if(kill(pid, 0) != 0)
    return false;
#  ifdef __linux__
  std::ifstream stat_file{"/proc/" + std::to_string(pid) + "/stat"};
  std::string stat;
  if(!std::getline(stat_file, stat))
    return false;
  // the state follows the parenthesised command name
  const auto end_of_name = stat.rfind(')');
  return end_of_name == std::string::npos || end_of_name + 2 >= stat.size() ||
         stat[end_of_name + 2] != 'Z';
#  else
  return true;
#  endif
}

/// Fork a process that starts a sub process with piped_processt and is then
/// terminated by signal \p sig, and require that the sub process terminates
/// as well.
static void require_sub_process_terminates_with_parent(int sig)
{
  int report[2];
  REQUIRE(pipe(report) == 0);
  // the sub process must not inherit the pipe, else reading it would wait
  // until the sub process terminates
  fcntl(report[0], F_SETFD, FD_CLOEXEC);
  fcntl(report[1], F_SETFD, FD_CLOEXEC);
  const pid_t parent = fork();
  if(parent == 0)
  {
    // Start a sub process, report its process id, and receive the signal.
    close(report[0]);
    alarm(30);
    try
    {
      install_signal_catcher();
      piped_processt process{
        {"/bin/sh", "-c", "echo $$; exec sleep 30"}, null_message_handler};
      std::string output = process.wait_receive();
      for(int i = 0; i < 100 && output.find('\n') == std::string::npos; ++i)
      {
        process.can_receive(100);
        output += process.receive();
      }
      if(
        write(report[1], output.c_str(), output.size()) ==
        static_cast<ssize_t>(output.size()))
      {
        close(report[1]);
        raise(sig);
      }
    }
    catch(...)
    {
    }
    _exit(1);
  }
  close(report[1]);
  std::string sub_process_id_text;
  char buffer[64];
  ssize_t bytes_read;
  while((bytes_read = read(report[0], buffer, sizeof(buffer))) > 0)
    sub_process_id_text.append(buffer, bytes_read);
  close(report[0]);
  const auto parent_status = wait_for_child(parent);
  const auto sub_process_id =
    string2optional_int(strip_string(sub_process_id_text));

  bool sub_process_terminated = false;
  if(sub_process_id.has_value() && *sub_process_id > 0)
  {
    for(int i = 0; i < 1000 && !sub_process_terminated; ++i)
    {
      sub_process_terminated = !process_is_running(*sub_process_id);
      if(!sub_process_terminated)
        usleep(10000);
    }
    if(!sub_process_terminated)
      kill(*sub_process_id, SIGKILL);
  }

  REQUIRE(parent != -1);
  REQUIRE(terminated_by(parent_status, sig));
  REQUIRE(sub_process_id.has_value());
  REQUIRE(sub_process_terminated);
}

TEST_CASE(
  "The sub process of a piped_processt is terminated when the process that "
  "created it receives SIGTERM",
  "[core][util][signal_catcher][piped_process]")
{
  // signal_catcher forwards SIGTERM to the sub process; on Linux and FreeBSD,
  // the parent death signal also terminates it
  require_sub_process_terminates_with_parent(SIGTERM);
}

#  if defined(__linux__) || defined(__FreeBSD__)
TEST_CASE(
  "The sub process of a piped_processt is terminated when the process that "
  "created it is killed by SIGKILL",
  "[core][util][piped_process]")
{
  // The sub process is sent SIGTERM when its parent terminates: by
  // PR_SET_PDEATHSIG on Linux and PROC_PDEATHSIG_CTL on FreeBSD. Other systems
  // have no such mechanism.
  require_sub_process_terminates_with_parent(SIGKILL);
}
#  endif
#endif
