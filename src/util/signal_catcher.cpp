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
#  include <unistd.h>
#endif

// Here we have an instance of an ugly global object.
// It keeps track of any child processes that we'll kill
// when we are told to terminate. "No child" is indicated by '0'.

#ifdef _WIN32
#else
// The signal handler reads child_pid, hence it must be a lock-free atomic.
static_assert(
  std::atomic<pid_t>::is_always_lock_free,
  "signal_catcher requires lock-free atomic access to pid_t");
static std::atomic<pid_t> child_pid{0};

void register_child(pid_t pid)
{
  PRECONDITION(child_pid == 0);
  child_pid = pid;
}

void unregister_child()
{
  PRECONDITION(child_pid != 0);
  child_pid = 0;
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

  // pass on to our child, if any
  const pid_t pid = child_pid.load();
  if(pid != 0)
    kill(pid, sig);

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
