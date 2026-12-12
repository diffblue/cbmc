/*******************************************************************\

Module: C Library Models

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// C Library Models

#ifndef CPROVER_CPROVER_C_LIBRARY_H
#define CPROVER_CPROVER_C_LIBRARY_H

class goto_modelt;
class message_handlert;
class symbolt;

/// Adds models of C library functions that the program calls but does not
/// define.  Without a model, the encoding treats a call to a function
/// without body as having no effect, and its result as arbitrary.  That
/// is, e.g., strlen returns any value, and strchr returns a pointer to any
/// memory, which cannot be dereferenced safely.  The models are
/// over-approximations written in C, using __CPROVER_cstrlen and
/// __CPROVER_is_cstring to describe strings.  The memory safety of the
/// arguments is checked at the call, see c_safety_checks.
void add_c_library(goto_modelt &, message_handlert &);

/// Returns true iff \p symbol is a function that has been added by
/// add_c_library
bool is_c_library_function(const symbolt &symbol);

#endif // CPROVER_CPROVER_C_LIBRARY_H
