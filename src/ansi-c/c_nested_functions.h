/*******************************************************************\

Module: C Language Type Checking

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Static chains for GCC nested functions

#ifndef CPROVER_ANSI_C_C_NESTED_FUNCTIONS_H
#define CPROVER_ANSI_C_C_NESTED_FUNCTIONS_H

#include <util/irep.h>

#include <utility>
#include <vector>

class codet;
class symbol_table_baset;

/// Make the GCC nested functions defined in \p outermost_function use the
/// activations of their enclosing functions that GCC's static chain provides.
///
/// A nested function that uses local variables (or parameters) of enclosing
/// functions must use those of the activation of the enclosing function in
/// which it was called by name, or in which its address was taken. Without
/// further work, symbolic execution would instead use the most recent
/// activation of the enclosing function, which differs when the enclosing
/// function is recursive. This lowering implements a static chain:
///
/// - Each nested function `N` that needs one gets an additional first
///   parameter `N::__CPROVER_static_chain` (marked with `#static_chain`): the
///   number of the activation of the function `D` it is defined in. On entry
///   to each activation of `D`, a fresh number is taken from a counter
///   `__CPROVER_static_chain_counter::N` and stored in a local variable
///   `N$activation` of `D`.
/// - For each variable `v` of an enclosing function that `N` uses, a table
///   `__CPROVER_static_chain::N::v` maps activation numbers to the address of
///   `v` in that activation. `D` fills in the tables at each declaration of
///   `N`, and `N` accesses `v` as `*__CPROVER_static_chain::N::v[chain]` with
///   `chain` its static chain. If `N` is called after the activation of `D`
///   has ended, these are pointers to dead objects. Being ghost state, the
///   counters and tables have the CPROVER prefix.
/// - Calls of `N` by name pass the activation number, which nested functions
///   obtain via their own static chain in the same way as variables.
/// - The address of `N`, like a GCC trampoline, is specific to the
///   activation: `(char *)&N + n` for activation number `n`. Removal of
///   function pointers (see remove_function_pointers) passes the pointer
///   offset as static chain when the pointer points to `N`.
///
/// Nested functions that use neither variables of enclosing functions nor
/// nested functions that need a static chain are not changed.
///
/// \param symbol_table: symbol table containing the nested functions, to which
///   the new symbols are added
/// \param outermost_function: name of the function that is not nested
/// \param outermost_body: body of \p outermost_function
/// \param nested_functions: pairs of each nested function defined (at any
///   depth) in \p outermost_function and the function it is defined in, in the
///   order of their definitions
/// \throws invalid_source_file_exceptiont if a nested function uses a
///   variable of an enclosing function in a type, such as a variable-length
///   array type
void lower_nested_functions(
  symbol_table_baset &symbol_table,
  const irep_idt &outermost_function,
  codet &outermost_body,
  const std::vector<std::pair<irep_idt, irep_idt>> &nested_functions);

#endif // CPROVER_ANSI_C_C_NESTED_FUNCTIONS_H
