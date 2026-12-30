\page piped-process The `piped_process` API

To utilise the `piped_process` API (`src/util/piped_process.{cpp, h}`) for
interprocess communication with any binary:

* You need to initialise it by calling the construct `piped_processt("binary with args")`.
  * If IPC fails before child process creation, or the child process cannot be
    created, you will get a `system_exceptiont`.
  * If the `binary command` does not correspond to a binary in the `$PATH` or is
    not a path to a binary itself, you'll read a string `Launching <xyz> failed with error: <error>`
    when you attempt to `receive()` output from the child process.
* The child process is automatically killed with SIGTERM when the destructor for
  the `piped_processt` object is called.
  * This will occur automatically when the `piped_processt` goes out of scope if
    it's locally scoped.
  * Except on Windows, the destructor waits for the child process to terminate
    and reaps it, so that no zombie process remains. If the child process has
    not terminated after about one second, for example because it ignores
    SIGTERM, the destructor kills it with SIGKILL.
  * Except on Windows, the child process is registered with `register_child`
    (`src/util/signal_catcher.h`), so that the SIGTERM handler that the tools
    install forwards SIGTERM to it.
  * On Linux and FreeBSD, the child process also receives SIGTERM when its
    parent terminates, even if the parent is killed by SIGKILL
    (`prctl(PR_SET_PDEATHSIG)` and `procctl(PROC_PDEATHSIG_CTL)`). Other
    systems, for example macOS, have no such mechanism: a child process whose
    parent was killed by SIGKILL keeps running until it reads the end of its
    input, which a solver only does once it has finished its current command.
* Use `send()` to send a string message to the child process' input.
  * This returns a `send_responset`, an enum that shows whether the
    sending of the message through the pipe succeeded or failed.
* Use `receive()` to read a string message from the child process' output.
  * It's always a good idea to guard a call to `receive` with `can_receive()`,
    so that receiving is blocked until there's something to receive.
    * `can_receive` with no arguments will default to infinite wait time for piped
      process readiness.
  * Alternatively, you can guard the call to `receive` with `wait_receivable`.
   `wait_receivable` takes an integer value representing `microseconds` of waiting
   time between checks for pipe readiness.
