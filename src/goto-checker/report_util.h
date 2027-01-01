/*******************************************************************\

Module: Bounded Model Checking Utilities

Author: Daniel Kroening, Peter Schrammel

\*******************************************************************/

/// \file
/// Bounded Model Checking Utilities

#ifndef CPROVER_GOTO_CHECKER_REPORT_UTIL_H
#define CPROVER_GOTO_CHECKER_REPORT_UTIL_H

#include "properties.h"

struct fault_location_infot;
class goto_trace_storaget;
class goto_tracet;
class optionst;
struct trace_optionst;
class ui_message_handlert;

/// Options that affect how the properties of a run are reported.
struct property_report_optionst
{
  /// Do not list passing properties in the plain-text report.
  bool hide_passing_properties;

  /// Do not list passing properties of CBMC's built-in library in the
  /// plain-text report.
  bool hide_passing_library_properties;

  /// Classify hidden properties by entry of CBMC's built-in library: the
  /// summary of hidden properties then has one group per library entry and
  /// one for the properties outside the library. Set for tools that offer
  /// --hide-passing-library-properties, such as cbmc (see
  /// \ref PARSE_OPTIONS_PROPERTY_REPORT). Tools that offer only
  /// --hide-passing-properties, such as jbmc, summarize the hidden
  /// properties by property class without such groups.
  bool classify_built_in_library;

  /// Take the report options from \p options, see
  /// \ref PARSE_OPTIONS_PROPERTY_REPORT and
  /// \ref PARSE_OPTIONS_HIDE_PASSING_PROPERTIES.
  explicit property_report_optionst(const optionst &options);
};

// The report options of tools that do not use CBMC's built-in library, such
// as jbmc: only --hide-passing-properties. --hide-passing-library-properties
// hides properties of CBMC's built-in library only, of which a Java program
// has none; and jbmc loads its Java models library from the class path like
// user code, so it cannot tell the properties of the models from those of
// user code either. The summary of hidden properties of these tools does not
// group properties by library entry.
#define OPT_HIDE_PASSING_PROPERTIES "(hide-passing-properties)"

#define HELP_HIDE_PASSING_PROPERTIES                                           \
  " {y--hide-passing-properties} \t do not list passing properties in the"     \
  " plain-text report; print their number per property class instead\n"

#define PARSE_OPTIONS_HIDE_PASSING_PROPERTIES(cmdline, options)                \
  if(cmdline.isset("hide-passing-properties"))                                 \
    options.set_option("hide-passing-properties", true);

// The report options of tools that use CBMC's built-in library, such as cbmc.
// Their summary of hidden properties groups the properties by library entry.
#define OPT_PROPERTY_REPORT                                                    \
  OPT_HIDE_PASSING_PROPERTIES                                                  \
  "(hide-passing-library-properties)"

#define HELP_PROPERTY_REPORT                                                   \
  " {y--hide-passing-properties} \t do not list passing properties in the"     \
  " plain-text report, including those of the built-in library (implies"       \
  " {y--hide-passing-library-properties})\n"                                   \
  " {y--hide-passing-library-properties} \t do not list passing properties"    \
  " of the built-in library in the plain-text report\n"

#define PARSE_OPTIONS_PROPERTY_REPORT(cmdline, options)                        \
  PARSE_OPTIONS_HIDE_PASSING_PROPERTIES(cmdline, options)                      \
  options.set_option("classify-built-in-library", true);                       \
  if(cmdline.isset("hide-passing-library-properties"))                         \
    options.set_option("hide-passing-library-properties", true);

void report_success(ui_message_handlert &);
void report_failure(ui_message_handlert &);
void report_inconclusive(ui_message_handlert &);
void report_error(ui_message_handlert &);

void output_properties(
  const propertiest &properties,
  std::size_t iterations,
  const property_report_optionst &report_options,
  ui_message_handlert &ui_message_handler);

void output_properties_with_traces(
  const propertiest &properties,
  const goto_trace_storaget &traces,
  const trace_optionst &trace_options,
  std::size_t iterations,
  const property_report_optionst &report_options,
  ui_message_handlert &ui_message_handler);

void output_properties_with_fault_localization(
  const propertiest &properties,
  const std::unordered_map<irep_idt, fault_location_infot> &,
  std::size_t iterations,
  const property_report_optionst &report_options,
  ui_message_handlert &ui_message_handler);

void output_properties_with_traces_and_fault_localization(
  const propertiest &properties,
  const goto_trace_storaget &traces,
  const trace_optionst &trace_options,
  const std::unordered_map<irep_idt, fault_location_infot> &,
  std::size_t iterations,
  const property_report_optionst &report_options,
  ui_message_handlert &ui_message_handler);

void output_error_trace_with_fault_localization(
  const goto_tracet &,
  const namespacet &,
  const trace_optionst &,
  const fault_location_infot &,
  ui_message_handlert &);

void output_overall_result(
  resultt result,
  ui_message_handlert &ui_message_handler);

#endif // CPROVER_GOTO_CHECKER_REPORT_UTIL_H
