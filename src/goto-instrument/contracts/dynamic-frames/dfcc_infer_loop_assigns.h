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

/// Collect identifiers that are local to `loop`: those of the variables
/// declared inside `loop`, and those of the variables declared outside of it
/// whose address is not taken, that only `loop` uses, and that are dead at its
/// head, where the contract clauses of each loop count as reads at its head
/// and at its latch.
std::unordered_set<irep_idt> gen_loop_locals_set(
  goto_functiont &goto_function,
  const dfcc_loop_nesting_graph_nodet &loop);

/// Collect the identifiers of the variables declared inside `loop`, i.e.,
/// those that have a DECL instruction in `loop`.
std::unordered_set<irep_idt>
gen_loop_declared_set(const dfcc_loop_nesting_graph_nodet &loop);

/// \brief Infer assigns clause targets for loops in `goto_function` from their
/// instructions and an alias analysis at the function level (with inlining),
/// and store the result in `inferred_loop_assigns_map`, a map from loop
/// numbers to the set of inferred assigns targets. \p write_set_type is the
/// type of the write set that DFCC passes to the functions it instruments.
void dfcc_infer_loop_assigns_for_function(
  std::map<std::size_t, assignst> &inferred_loop_assigns_map,
  goto_functionst &goto_functions,
  const goto_functiont &goto_function,
  const typet &write_set_type,
  message_handlert &message_handler,
  const namespacet &ns);

#endif
