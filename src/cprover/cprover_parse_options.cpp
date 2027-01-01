/*******************************************************************\

Module: CPROVER Command Line Option Processing

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// cprover Command Line Options Processing

#include "cprover_parse_options.h"

#include <util/config.h>
#include <util/cout_message.h>
#include <util/exit_codes.h>
#include <util/help_formatter.h>
#include <util/options.h>
#include <util/parse_options.h>
#include <util/signal_catcher.h>
#include <util/ui_message.h>
#include <util/unicode.h>
#include <util/version.h>

#include <goto-programs/adjust_float_expressions.h>
#include <goto-programs/goto_inline.h>
#include <goto-programs/initialize_goto_model.h>
#include <goto-programs/loop_ids.h>
#include <goto-programs/remove_function_pointers.h>
#include <goto-programs/set_properties.h>
#include <goto-programs/show_properties.h>

#include <ansi-c/ansi_c_language.h>
#include <ansi-c/gcc_version.h>
#include <langapi/mode.h>

#include "c_safety_checks.h"
#include "format_hooks.h"
#include "instrument_contracts.h"
#include "instrument_given_invariants.h"
#include "memory_leak_check.h"
#include "state_encoding.h"

#include <fstream> // IWYU pragma: keep
#include <iostream>

static void show_goto_functions(const goto_modelt &goto_model)
{
  // sort alphabetically
  const auto sorted = goto_model.goto_functions.sorted();

  const namespacet ns(goto_model.symbol_table);
  for(const auto &fun : sorted)
  {
    const symbolt &symbol = ns.lookup(fun->first);
    const bool has_body = fun->second.body_available();

    if(has_body)
    {
      std::cout << "^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\n\n";

      std::cout << symbol.display_name() << " /* " << symbol.name << " */\n";
      fun->second.body.output(std::cout);
    }
  }
}

static void show_functions_with_loops(const goto_modelt &goto_model)
{
  // sort alphabetically
  const auto sorted = goto_model.goto_functions.sorted();

  const namespacet ns(goto_model.symbol_table);
  for(const auto &fun : sorted)
  {
    const symbolt &symbol = ns.lookup(fun->first);

    if(symbol.is_file_local)
      continue;

    bool has_loop = false;
    for(auto &instruction : fun->second.body.instructions)
      if(instruction.is_backwards_goto())
        has_loop = true;

    if(has_loop)
      std::cout << symbol.display_name() << '\n';
  }
}

int cprover_parse_optionst::main()
{
  try
  {
    install_signal_catcher();

    cmdlinet cmdline;

    if(cmdline.parse(argc, argv, CPROVER_OPTIONS))
    {
      std::cerr << "Usage error!" << '\n';
      return CPROVER_EXIT_USAGE_ERROR;
    }

    if(cmdline.isset("version"))
    {
      std::cout << CBMC_VERSION << '\n';
      return CPROVER_EXIT_SUCCESS;
    }

    if(cmdline.isset('?') || cmdline.isset("help") || cmdline.isset('h'))
    {
      help();
      return CPROVER_EXIT_SUCCESS;
    }

    register_language(new_ansi_c_language);
    format_hooks();

    if(cmdline.args.empty())
    {
      std::cerr << "Please provide a program to verify\n";
      return CPROVER_EXIT_INCORRECT_TASK;
    }

    config.set(cmdline);

    // configure gcc, if required
    if(config.ansi_c.preprocessor == configt::ansi_ct::preprocessort::GCC)
    {
      gcc_versiont gcc_version;
      gcc_version.get("gcc");
      configure_gcc(gcc_version);
    }

    console_message_handlert message_handler;
    null_message_handlert null_message_handler;

    if(cmdline.isset("verbose"))
      message_handler.set_verbosity(messaget::M_PROGRESS);
    else
      message_handler.set_verbosity(messaget::M_STATUS);

    optionst options;
    auto goto_model =
      initialize_goto_model(cmdline.args, message_handler, options);

    auto &remove_function_pointers_message_handler =
      cmdline.isset("verbose")
        ? static_cast<message_handlert &>(message_handler)
        : static_cast<message_handlert &>(null_message_handler);

    remove_function_pointers(
      remove_function_pointers_message_handler, goto_model, false);

    adjust_float_expressions(goto_model);
    instrument_given_invariants(goto_model);

    bool perform_inlining;

    if(cmdline.isset("smt2"))
    {
      perform_inlining = !cmdline.isset("no-inline");
    }
    else
    {
      perform_inlining = cmdline.isset("inline");
    }

    if(!perform_inlining)
      instrument_contracts(goto_model);

    if(cmdline.isset("memory-leak-check"))
      memory_leak_check(goto_model);

    if(!cmdline.isset("no-safety"))
    {
      // The standard checks are those that cbmc performs by default.
      const bool standard_checks = !cmdline.isset("no-standard-checks");

      // --X-check enables the check, --no-X-check disables it, and
      // --no-standard-checks changes the default to disabled.
      auto check_enabled = [&cmdline, standard_checks](const std::string &check)
      {
        return (standard_checks || cmdline.isset(check.c_str())) &&
               !cmdline.isset(("no-" + check).c_str());
      };

      c_safety_checks_optionst safety_options;
      safety_options.bounds_check = check_enabled("bounds-check");
      safety_options.pointer_check = check_enabled("pointer-check");
      safety_options.div_by_zero_check = check_enabled("div-by-zero-check");
      safety_options.signed_overflow_check =
        check_enabled("signed-overflow-check");
      safety_options.undefined_shift_check =
        check_enabled("undefined-shift-check");
      c_safety_checks(goto_model, safety_options);
    }

    if(cmdline.isset("no-assertions"))
      no_assertions(goto_model);

    label_properties(goto_model);

    // bool perform_inlining = false;
    bool variable_encoding = cmdline.isset("variables");

    if(perform_inlining || variable_encoding)
    {
      std::cout << "Performing inlining\n";
      goto_inline(goto_model, message_handler, false);
    }

    goto_model.goto_functions.compute_target_numbers();
    goto_model.goto_functions.compute_location_numbers();

    if(cmdline.isset("show-goto-functions"))
    {
      show_goto_functions(goto_model);
      return CPROVER_EXIT_SUCCESS;
    }

    // show loop ids?
    if(cmdline.isset("show-loops"))
    {
      show_loop_ids(ui_message_handlert::uit::PLAIN, goto_model);
      return CPROVER_EXIT_SUCCESS;
    }

    if(cmdline.isset("show-functions-with-loops"))
    {
      show_functions_with_loops(goto_model);
      return CPROVER_EXIT_SUCCESS;
    }

    if(cmdline.isset("validate-goto-model"))
    {
      goto_model.validate();
    }

    if(cmdline.isset("show-properties"))
    {
      ui_message_handlert ui_message_handler(cmdline, "cprover");
      show_properties(goto_model, ui_message_handler);
      return CPROVER_EXIT_SUCCESS;
    }

    // gcc produces a spurious warning for std::optional<irep_idt> if
    // initialised with ternary operator. Initialising with an immediately
    // invoked lambda avoids this.
    const auto contract = [&]() -> std::optional<irep_idt> {
      if(cmdline.isset("contract"))
        return {cmdline.get_value("contract")};
      else
        return {};
    }();

    if(cmdline.isset("smt2") || cmdline.isset("text") || variable_encoding)
    {
      auto format = cmdline.isset("smt2") ? state_encoding_formatt::SMT2
                                          : state_encoding_formatt::ASCII;

      if(cmdline.isset("outfile"))
      {
        auto file_name = cmdline.get_value("outfile");
        std::ofstream out(widen_if_needed(file_name));

        if(!out)
        {
          std::cerr << "failed to open " << file_name << '\n';
          return CPROVER_EXIT_PARSE_ERROR;
        }

        if(variable_encoding)
          ::variable_encoding(goto_model, format, out);
        else
          state_encoding(goto_model, format, perform_inlining, contract, out);

        std::cout << "formula written to " << file_name << '\n';
      }
      else
      {
        if(variable_encoding)
          ::variable_encoding(goto_model, format, std::cout);
        else
          state_encoding(
            goto_model, format, perform_inlining, contract, std::cout);
      }

      if(!cmdline.isset("solve"))
        return CPROVER_EXIT_SUCCESS;
    }

    solver_optionst solver_options;

    if(cmdline.isset("unwind"))
    {
      solver_options.loop_limit = std::stoull(cmdline.get_value("unwind"));
    }
    else
      solver_options.loop_limit = 1;

    solver_options.trace = cmdline.isset("trace");
    solver_options.verbose = cmdline.isset("verbose");

    // solve
    auto result = state_encoding_solver(
      goto_model, perform_inlining, contract, solver_options);

    switch(result)
    {
    case solver_resultt::ALL_PASS:
      return CPROVER_EXIT_SUCCESS;

    case solver_resultt::SOME_FAIL:
      return CPROVER_EXIT_VERIFICATION_UNSAFE;

    case solver_resultt::ERROR:
      return CPROVER_EXIT_INTERNAL_ERROR;
    }
  }
  catch(const cprover_exception_baset &e)
  {
    std::cerr << "error: " << e.what() << '\n';
    return CPROVER_EXIT_EXCEPTION;
  }

  UNREACHABLE; // to silence a gcc warning
}

/// display command line help
void cprover_parse_optionst::help()
{
  std::cout << '\n';

  std::cout << '\n'
            << banner_string("CPROVER", CBMC_VERSION) << '\n'
            << align_center_with_border("Copyright 2022") << '\n';

  std::cout << help_formatter(
    "\n"
    "Usage:                     \tPurpose:\n"
    "\n"
    " {bcprover} [{y-?}] [{y-h}] [{y--help}] \t show this help\n"
    " {bcprover} {usource-file.c}    \t convert a given C program\n"
    "\n"
    "Other options:\n"
    " {y--inline} \t perform function call inlining before"
    " generating the formula\n"
    " {y--no-safety} \t disable all safety checks: the standard checks"
    " below and the checks of the arguments of free, realloc, memcmp,"
    " memchr, memset and strlen\n"
    " {y--no-standard-checks} \t disable the standard checks, i.e., the"
    " checks below, which are enabled by default (as in cbmc); the"
    " options below can then enable them individually, and"
    " {y--no-}{uX}{y-check} takes precedence over {y--}{uX}{y-check}\n"
    " {y--bounds-check} \t enable array bounds checks (default on)\n"
    " {y--no-bounds-check} \t disable array bounds checks\n"
    " {y--pointer-check} \t enable pointer checks (default on)\n"
    " {y--no-pointer-check} \t disable pointer checks\n"
    " {y--div-by-zero-check} \t enable division by zero checks"
    " (default on)\n"
    " {y--no-div-by-zero-check} \t disable division by zero checks\n"
    " {y--signed-overflow-check} \t enable signed arithmetic overflow"
    " checks (default on)\n"
    " {y--no-signed-overflow-check} \t disable signed arithmetic overflow"
    " checks\n"
    " {y--undefined-shift-check} \t enable checks for undefined shifts"
    " (default on)\n"
    " {y--no-undefined-shift-check} \t disable checks for undefined"
    " shifts\n"
    " {y--memory-leak-check} \t check that malloc'd memory is freed\n"
    " {y--contract} {ufunction} \t check contract of given function\n"
    " {y--outfile} {ufile-name} \t set output file for formula\n"
    " {y--smt2} \t output formula in SMT-LIB2 format\n"
    " {y--text} \t output formula in text format\n"
    "\n");
}
