/*******************************************************************\

Module: k-induction

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// k-induction

#ifndef CPROVER_GOTO_INSTRUMENT_K_INDUCTION_H
#define CPROVER_GOTO_INSTRUMENT_K_INDUCTION_H

class goto_modelt;
class message_handlert;

/// Instrument the outermost loops of all functions for one of the two cases of
/// k-induction. The base case unwinds each loop \p k times. The step case
/// starts the loop in an arbitrary state, assumes the assertions of the loop
/// for \p k iterations and checks them in the next one. Nested loops are
/// copied with the body of the loop that contains them, but are not
/// instrumented themselves; a warning is issued for each loop that contains
/// nested loops.
/// \param goto_model: the model to instrument
/// \param base_case: instrument for the base case
/// \param step_case: instrument for the step case
/// \param k: the number of iterations, at least 1
/// \param message_handler: receives the warnings
void k_induction(
  goto_modelt &goto_model,
  bool base_case,
  bool step_case,
  unsigned k,
  message_handlert &message_handler);

#endif // CPROVER_GOTO_INSTRUMENT_K_INDUCTION_H
