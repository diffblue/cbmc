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

  /// Take the report options from \p options, see
  /// \ref PARSE_OPTIONS_PROPERTY_REPORT.
  explicit property_report_optionst(const optionst &options);
};

#define OPT_PROPERTY_REPORT                                                    \
  "(hide-passing-properties)"                                                  \
  "(hide-passing-library-properties)"

#define HELP_PROPERTY_REPORT                                                   \
  " {y--hide-passing-properties} \t do not list passing properties in the"     \
  " plain-text report, including those of the built-in library (implies"       \
  " {y--hide-passing-library-properties})\n"                                   \
  " {y--hide-passing-library-properties} \t do not list passing properties"    \
  " of the built-in library in the plain-text report\n"

#define PARSE_OPTIONS_PROPERTY_REPORT(cmdline, options)                        \
  if(cmdline.isset("hide-passing-properties"))                                 \
    options.set_option("hide-passing-properties", true);                       \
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
