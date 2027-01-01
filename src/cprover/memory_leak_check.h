/*******************************************************************\

Module: Memory Leak Check

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Memory Leak Check

#ifndef CPROVER_CPROVER_MEMORY_LEAK_CHECK_H
#define CPROVER_CPROVER_MEMORY_LEAK_CHECK_H

class goto_modelt;

/// Instruments the program with a check for memory leaks, in the style of
/// cbmc's --memory-leak-check.  The variable __CPROVER_memory_leak tracks
/// one dynamically allocated object, which is chosen nondeterministically
/// among the results of `malloc`.  `free` resets the variable when it is
/// given that object.  The program entry point asserts that the variable
/// is NULL when the program terminates, i.e., that the object that was
/// chosen has been freed.
///
/// The check is only meaningful when the program entry point is checked
/// together with its callees, e.g., when using --inline.  Only `malloc` and
/// `free` are considered.
void memory_leak_check(goto_modelt &);

#endif // CPROVER_CPROVER_MEMORY_LEAK_CHECK_H
