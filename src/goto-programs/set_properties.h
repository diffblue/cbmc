/*******************************************************************\

Module: Set the properties to check

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Set the properties to check

#ifndef CPROVER_GOTO_PROGRAMS_SET_PROPERTIES_H
#define CPROVER_GOTO_PROGRAMS_SET_PROPERTIES_H

#include "goto_program.h"

#include <list>
#include <string>
#include <unordered_set>

class goto_functionst;
class goto_modelt;
class symbolt;

void set_properties(
  goto_functionst &goto_functions,
  const std::list<std::string> &properties);

void set_properties(
  goto_modelt &goto_model,
  const std::list<std::string> &properties);

/// Turn the assertions of \p goto_model that \p properties does not name
/// into SKIP instructions.
/// \param goto_model: the program
/// \param properties: the identifiers of the properties to keep
/// \param further_properties: identifiers that \p properties may contain
///   although no assertion of \p goto_model has them, such as those of the
///   assertions that symbolic execution adds
/// \throws invalid_command_line_argument_exceptiont if \p properties contains
///   an identifier that is neither that of an assertion of \p goto_model nor
///   in \p further_properties
void set_properties(
  goto_modelt &goto_model,
  const std::list<std::string> &properties,
  const std::unordered_set<irep_idt> &further_properties);

/// Identifier of the unwinding assertion that symbolic execution adds when it
/// stops unwinding the loop that \p backward_goto closes
irep_idt unwinding_assertion_property_id(
  const goto_programt::instructiont &backward_goto);

/// Identifier of the assertion that symbolic execution adds when it stops
/// unwinding the recursion of \p function_id
irep_idt recursion_property_id(const irep_idt &function_id);

/// Identifier of the assertion that symbolic execution adds when \p call, a
/// function call, calls \p callee, a function without a body
irep_idt no_body_property_id(
  const goto_programt::instructiont &call,
  const irep_idt &callee);

/// Description of the unwinding assertion of the loop that \p backward_goto
/// closes
std::string unwinding_assertion_description(
  const goto_programt::instructiont &backward_goto);

/// Description of the unwinding assertion of a recursion
std::string recursion_assertion_description();

/// Description of the assertion that symbolic execution adds when a call
/// calls \p callee, a function without a body
std::string no_body_assertion_description(const symbolt &callee);

void label_properties(goto_functionst &);
void label_properties(irep_idt function_identifier, goto_programt &);
void label_properties(goto_modelt &);

#endif // CPROVER_GOTO_PROGRAMS_SET_PROPERTIES_H
