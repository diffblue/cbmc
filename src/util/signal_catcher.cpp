/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

Date:

\*******************************************************************/

#include "signal_catcher.h"
#include "invariant.h"

#if defined(_WIN32)
#else
#  include <sys/wait.h>

#  include <atomic>
#  include <csignal>
#  include <cstddef>
#  include <cstdlib>
#  include <cstring>
#  include <unistd.h>
#endif

// Here we have an instance of an ugly global object.
// It keeps track of any child processes that we'll kill
// when we are told to terminate. A free slot is indicated by '0'.

#ifdef _WIN32
#else
// The signal handler reads these, hence they must be lock-free atomics.
static_assert(
  std::atomic<pid_t>::is_always_lock_free,
  "signal_catcher requires lock-free atomic access to pid_t");

/// Maximum number of child processes that can be registered at the same time.
static constexpr std::size_t max_children = 16;

/// Child processes that \ref signal_catcher forwards the signal to, 0
/// indicates an unused entry.
static std::atomic<pid_t> child_pids[max_children];

void register_child(pid_t pid)
{
  PRECONDITION(pid > 0);
  for(auto &child_pid : child_pids)
  {
    pid_t expected = 0;
    if(child_pid.compare_exchange_strong(expected, pid))
      return;
  }
}

void unregister_child(pid_t pid)
{
  PRECONDITION(pid > 0);
  for(auto &child_pid : child_pids)
  {
    pid_t expected = pid;
    if(child_pid.compare_exchange_strong(expected, 0))
      return;
  }
}

static_assert(
  std::atomic<char *>::is_always_lock_free,
  "signal_catcher requires lock-free atomic access to pointers");

/// Maximum number of temporary files that can be registered at the same time.
static constexpr std::size_t max_temporary_files = 64;

/// The processes that registered the entries of \ref temporary_files, 0
/// indicates an unused entry. A process forked by the registering process
/// inherits the entries, but must not remove the files.
static std::atomic<pid_t> temporary_file_owners[max_temporary_files];

/// Copies, allocated with strdup, of the names of the temporary files that
/// \ref signal_catcher removes, or nullptr. The copies are made when the files
/// are registered, as the signal handler must not allocate memory.
static std::atomic<char *> temporary_files[max_temporary_files];

void register_temporary_file(const std::string &name)
{
  char *copy = strdup(name.c_str());
  if(copy == nullptr)
    return;
  const pid_t self = getpid();
  for(std::size_t i = 0; i < max_temporary_files; ++i)
  {
    pid_t expected = 0;
    if(temporary_file_owners[i].compare_exchange_strong(expected, self))
    {
      temporary_files[i].store(copy);
      return;
    }
  }
  // all entries are in use
  free(copy);
}

void unregister_temporary_file(const std::string &name)
{
  const pid_t self = getpid();
  for(std::size_t i = 0; i < max_temporary_files; ++i)
  {
    if(temporary_file_owners[i].load() != self)
      continue;
    char *const registered = temporary_files[i].load();
    if(registered == nullptr || name != registered)
      continue;
    // Remove the entry before freeing the name, which the signal handler may
    // read until then.
    temporary_files[i].store(nullptr);
    temporary_file_owners[i].store(0);
    free(registered);
    return;
  }
}
#endif

void install_signal_catcher()
{
#if defined(_WIN32)
#else
  // declare act to deal with action on signal set
  // NOLINTNEXTLINE(readability/identifiers)
  static struct sigaction act;

  act.sa_handler = signal_catcher;
  act.sa_flags = 0;
  sigfillset(&(act.sa_mask));

  // install signal handler
  sigaction(SIGTERM, &act, nullptr);
#endif
}

void remove_signal_catcher()
{
#if defined(_WIN32)
#else
  // declare act to deal with action on signal set
  // NOLINTNEXTLINE(readability/identifiers)
  static struct sigaction act;

  act.sa_handler = SIG_DFL;
  act.sa_flags = 0;
  sigfillset(&(act.sa_mask));

  sigaction(SIGTERM, &act, nullptr);
#endif
}

void signal_catcher(int sig)
{
#if defined(_WIN32)
  (void)sig; // unused parameter
#else
  // Only async-signal-safe functions may be used here: the signal may have
  // interrupted any code, including malloc or free.

  // Pass on to our children, if any. A registered child may have been reaped
  // already, as run() unregisters its child only after waitpid has returned,
  // and its process id may then belong to an unrelated process. waitpid with
  // WNOHANG returns 0 only for a child of this process that has not
  // terminated. It reaps a child that has terminated, which needs no signal,
  // and fails for a process id that is not that of a child of this process.
  // While this handler runs, no other code of this process can reap the child
  // (the tools do not reap children in other threads), so kill signals a child
  // of this process.
  for(const auto &child_pid : child_pids)
  {
    const pid_t pid = child_pid.load();
    if(pid != 0 && waitpid(pid, nullptr, WNOHANG) == 0)
      kill(pid, sig);
  }

  // remove the temporary files that this process registered
  const pid_t self = getpid();
  for(std::size_t i = 0; i < max_temporary_files; ++i)
  {
    if(temporary_file_owners[i].load() != self)
      continue;
    const char *const name = temporary_files[i].load();
    if(name != nullptr)
      unlink(name);
  }

  // Terminate with the default action of the signal, so that our parent
  // process sees that we were terminated by this signal.
  // NOLINTNEXTLINE(readability/identifiers)
  struct sigaction act;
  act.sa_handler = SIG_DFL;
  act.sa_flags = 0;
  sigemptyset(&act.sa_mask);
  sigaction(sig, &act, nullptr);

  // The signal is blocked while its handler runs: unblock it, which delivers
  // the signal raised below.
  sigset_t unblock;
  sigemptyset(&unblock);
  sigaddset(&unblock, sig);
  sigprocmask(SIG_UNBLOCK, &unblock, nullptr);
  raise(sig);

  // not reached when the default action of sig terminates the process
  _exit(128 + sig);
#endif
}
