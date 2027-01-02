/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_ANSI_C_ANSI_C_ENTRY_POINT_H
#define CPROVER_ANSI_C_ANSI_C_ENTRY_POINT_H

#include <util/cprover_prefix.h>

/// The function that normal program termination (a call of `exit`, or the
/// return from the entry function) calls: it calls the functions registered
/// with `atexit` and the destructor functions (see ansi_c_entry_point).
#define EXIT_HANDLERS_FUNCTION CPROVER_PREFIX "run_exit_handlers"

class message_handlert;
class symbol_table_baset;
class symbolt;
struct c_object_factory_parameterst;

bool ansi_c_entry_point(
  symbol_table_baset &symbol_table,
  message_handlert &message_handler,
  const c_object_factory_parameterst &object_factory_parameters);

bool generate_ansi_c_start_function(
  const symbolt &symbol,
  symbol_table_baset &symbol_table,
  message_handlert &message_handler,
  const c_object_factory_parameterst &object_factory_parameters);

#endif // CPROVER_ANSI_C_ANSI_C_ENTRY_POINT_H
