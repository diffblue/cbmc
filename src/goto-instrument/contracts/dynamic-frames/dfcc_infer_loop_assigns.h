/*******************************************************************\

Module: Dynamic frame condition checking

Author: Remi Delmas, delmasrd@amazon.com

\*******************************************************************/

/// \file
/// Infer a set of assigns clause targets for a natural loop.

#ifndef CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_INFER_LOOP_ASSIGNS_H
#define CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_INFER_LOOP_ASSIGNS_H

#include <goto-instrument/loop_utils.h>

class namespacet;
class message_handlert;
struct dfcc_loop_nesting_graph_nodet;

/// Collect identifiers that are local to `loop`, i.e., those of variables
/// declared inside `loop`.
std::unordered_set<irep_idt> gen_loop_locals_set(
  goto_functiont &goto_function,
  const dfcc_loop_nesting_graph_nodet &loop);

/// The targets inferred for the assigns clause of a loop.
struct dfcc_inferred_loop_assignst
{
  /// The loop's frame: writes in the loop are checked against these targets,
  /// and the enclosing frame must include them.
  assignst frame;
  /// Objects that the loop must havoc, but that no frame needs to include:
  /// the local statics of the functions that the loop calls, which DFCC adds
  /// to the write set that a function receives, and the globals that the
  /// function does not mention and that only functions that DFCC does not
  /// instrument (see dfcc_is_cprover_function_symbol) write.
  assignst havoc_only;
};

/// \brief Infer assigns clause targets for loops in `goto_function` from their
/// instructions and an alias analysis at the function level (with inlining),
/// and store the result in `inferred_loop_assigns_map`, a map from loop
/// numbers to the inferred assigns targets. \p write_set_type is the type of
/// the write set that DFCC passes to the functions it instruments.
void dfcc_infer_loop_assigns_for_function(
  std::map<std::size_t, dfcc_inferred_loop_assignst> &inferred_loop_assigns_map,
  goto_functionst &goto_functions,
  const goto_functiont &goto_function,
  const typet &write_set_type,
  message_handlert &message_handler,
  const namespacet &ns);

#endif
