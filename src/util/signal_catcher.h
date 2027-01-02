/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_UTIL_SIGNAL_CATCHER_H
#define CPROVER_UTIL_SIGNAL_CATCHER_H

/// Install \ref signal_catcher as the handler of SIGTERM (not on Windows).
void install_signal_catcher();
/// Restore the default action of SIGTERM.
void remove_signal_catcher();
/// Handler of SIGTERM: send \p sig to all registered child processes, then
/// terminate this process with the default action of \p sig. The handler
/// only calls async-signal-safe functions: in particular, it does not call
/// exit(), which would run static destructors and atexit handlers, and these
/// deadlock or corrupt the heap when the signal interrupted malloc or free.
void signal_catcher(int sig);

#ifndef _WIN32
#  include <sys/types.h>
/// Register child process \p pid so that \ref signal_catcher forwards the
/// signal to it. Only a fixed number of child processes can be registered at
/// the same time; further ones are not tracked.
void register_child(pid_t pid);
/// Stop forwarding signals to child process \p pid. Does nothing if \p pid is
/// not registered.
void unregister_child(pid_t pid);
#endif

#endif // CPROVER_UTIL_SIGNAL_CATCHER_H
