/*******************************************************************\

Module: Branch Instrumentation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Branch Instrumentation

#ifndef CPROVER_GOTO_INSTRUMENT_BRANCH_H
#define CPROVER_GOTO_INSTRUMENT_BRANCH_H

#include <util/irep.h>

#include <set>

class goto_modelt;

/// Instrument each conditional jump in each function, other than the
/// functions in \p hooks and the `__CPROVER_` functions, see
/// skip_instrumentation, to call \p id with the argument "taken" or
/// "not-taken" on the respective outcome.
/// \param goto_model: goto model to instrument
/// \param id: function to call
/// \param hooks: functions not to instrument: \p id and the functions that
///   other instrumentation passes insert calls of
void branch(
  goto_modelt &goto_model,
  const irep_idt &id,
  const std::set<irep_idt> &hooks);

#endif // CPROVER_GOTO_INSTRUMENT_BRANCH_H
