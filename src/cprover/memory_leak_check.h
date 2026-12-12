/*******************************************************************\

Module: Memory Leak Check

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Memory Leak Check

#ifndef CPROVER_CPROVER_MEMORY_LEAK_CHECK_H
#define CPROVER_CPROVER_MEMORY_LEAK_CHECK_H

#include <util/irep.h>

class goto_modelt;

/// The identifier of the variable that tracks the object that is checked for
/// a memory leak.  The instrumentation maintains that the variable is either
/// NULL or points to a live object that was returned by `malloc`.
const irep_idt &memory_leak_tracked_object_identifier();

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

/// Adds assumptions that the tracked object is NULL to the program entry
/// point where this holds on all paths, i.e., after the initialization of
/// the tracked object and before any instruction that may make it non-NULL.
/// The assumptions are placed before the branches and assumptions, which
/// stops the propagation of the leak property's proof obligation into the
/// code before the first allocation.  To be called after inlining.
void memory_leak_assumptions(goto_modelt &);

#endif // CPROVER_CPROVER_MEMORY_LEAK_CHECK_H
