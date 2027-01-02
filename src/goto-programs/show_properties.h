/*******************************************************************\

Module: Show the properties

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Show the properties

#ifndef CPROVER_GOTO_PROGRAMS_SHOW_PROPERTIES_H
#define CPROVER_GOTO_PROGRAMS_SHOW_PROPERTIES_H

#include <util/irep.h>

#include <map>
#include <optional>

class json_arrayt;
class namespacet;
class goto_modelt;
class goto_programt;
class goto_functionst;
class source_locationt;
class ui_message_handlert;

#define OPT_SHOW_PROPERTIES \
  "(show-properties)"

#define HELP_SHOW_PROPERTIES                                                   \
  " {y--show-properties} \t show the properties, but don't run analysis\n"

void show_properties(
  const goto_modelt &,
  ui_message_handlert &ui_message_handler);

/// Show the properties of \p goto_model and, after those of each function,
/// those of the ASSERT instructions that \p further_assertions has for that
/// function: assertions that are not part of the program (such as those that
/// symbolic execution adds).
void show_properties(
  const goto_modelt &goto_model,
  const std::map<irep_idt, goto_programt> &further_assertions,
  ui_message_handlert &ui_message_handler);

void show_properties(
  const namespacet &ns,
  ui_message_handlert &ui_message_handler,
  const goto_functionst &goto_functions);

/// Show the properties of \p goto_functions and, after those of each
/// function, those of the ASSERT instructions that \p further_assertions has
/// for that function (see the overload taking a goto_modelt).
void show_properties(
  const namespacet &ns,
  ui_message_handlert &ui_message_handler,
  const goto_functionst &goto_functions,
  const std::map<irep_idt, goto_programt> &further_assertions);

/// \brief Returns a source_locationt that corresponds
/// to the property given by an irep_idt.
/// \param property: irep_idt that identifies property
/// \param goto_functions: program in which to search for
///   the property
/// \return optional<source_locationt> the location of the
///   property, if found.
std::optional<source_locationt>
find_property(const irep_idt &property, const goto_functionst &goto_functions);

/// \brief Collects the properties in the goto program into a `json_arrayt`
/// \param json_properties: JSON array to hold the properties
/// \param ns: namespace
/// \param identifier: function id of the goto program
/// \param goto_program: the goto program
void convert_properties_json(
  json_arrayt &json_properties,
  const namespacet &ns,
  const irep_idt &identifier,
  const goto_programt &goto_program);

#endif // CPROVER_GOTO_PROGRAMS_SHOW_PROPERTIES_H
