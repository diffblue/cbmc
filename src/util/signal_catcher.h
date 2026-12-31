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
/// Handler of SIGTERM: send \p sig to the registered child processes that have
/// not terminated, remove the registered temporary files, then terminate this
/// process with the default action of \p sig. The handler only calls
/// async-signal-safe functions: in particular, it does not call exit(), which
/// would run static destructors and atexit handlers, and these deadlock or
/// corrupt the heap when the signal interrupted malloc or free.
void signal_catcher(int sig);

#ifndef _WIN32
#  include <sys/types.h>

#  include <string>

/// Register child process \p pid so that \ref signal_catcher forwards the
/// signal to it. Only a fixed number of child processes can be registered at
/// the same time; further ones are not tracked. \ref signal_catcher only
/// signals a registered process that is a child of the process that runs it
/// and has not been reaped: the process id of a child that has been reaped may
/// belong to an unrelated process.
void register_child(pid_t pid);
/// Stop forwarding signals to child process \p pid. Does nothing if \p pid is
/// not registered.
void unregister_child(pid_t pid);

/// Register the temporary file \p name so that \ref signal_catcher removes it
/// when it runs in this process (and not in a process forked by this one).
/// Only a fixed number of files can be registered at the same time; further
/// ones are not removed.
void register_temporary_file(const std::string &name);
/// Stop removing the temporary file \p name in \ref signal_catcher. Does
/// nothing if \p name is not registered.
void unregister_temporary_file(const std::string &name);
#endif

#endif // CPROVER_UTIL_SIGNAL_CATCHER_H
