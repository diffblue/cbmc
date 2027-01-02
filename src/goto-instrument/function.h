/*******************************************************************\

Module: Function Entering and Exiting

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Function Entering and Exiting

#ifndef CPROVER_GOTO_INSTRUMENT_FUNCTION_H
#define CPROVER_GOTO_INSTRUMENT_FUNCTION_H

#include <util/irep.h>

#include <set>

class goto_functiont;
class goto_modelt;
class symbol_table_baset;

class code_function_callt function_to_call(
  symbol_table_baset &,
  const irep_idt &id,
  const irep_idt &argument);

/// Decide whether function_enter, function_exit and branch leave a function
/// alone: a `__CPROVER_` function, a function without a body, which has no
/// entry point, exit point or branch point to instrument, or one of the
/// functions that these passes insert calls of (the hooks), which would
/// otherwise call themselves or each other without bound.
/// \param name: name of the function
/// \param goto_function: the function
/// \param hooks: the functions that the passes insert calls of
/// \return true if the function is not to be instrumented
bool skip_instrumentation(
  const irep_idt &name,
  const goto_functiont &goto_function,
  const std::set<irep_idt> &hooks);

/// Insert a call of \p id at the start of each function with a body, other
/// than the functions in \p hooks and the `__CPROVER_` functions, see
/// skip_instrumentation.
/// \param goto_model: goto model to instrument
/// \param id: function to call; it is passed the name of the function that
///   is entered
/// \param hooks: functions not to instrument: \p id and the functions that
///   other instrumentation passes insert calls of
void function_enter(
  goto_modelt &goto_model,
  const irep_idt &id,
  const std::set<irep_idt> &hooks);

/// Insert a call of \p id at the end of each function with a body, other
/// than the functions in \p hooks and the `__CPROVER_` functions, see
/// skip_instrumentation.
/// \param goto_model: goto model to instrument
/// \param id: function to call; it is passed the name of the function that
///   is left
/// \param hooks: functions not to instrument: \p id and the functions that
///   other instrumentation passes insert calls of
void function_exit(
  goto_modelt &goto_model,
  const irep_idt &id,
  const std::set<irep_idt> &hooks);

#endif // CPROVER_GOTO_INSTRUMENT_FUNCTION_H
