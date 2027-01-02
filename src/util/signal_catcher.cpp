/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

Date:

\*******************************************************************/

#include "signal_catcher.h"
#include "invariant.h"

#if defined(_WIN32)
#else
#  include <atomic>
#  include <csignal>
#  include <cstddef>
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

  // pass on to our children, if any
  for(const auto &child_pid : child_pids)
  {
    const pid_t pid = child_pid.load();
    if(pid != 0)
      kill(pid, sig);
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
