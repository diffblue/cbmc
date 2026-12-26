/*******************************************************************\

Module: Dynamic frame condition checking for function contracts

Author: Remi Delmas, delmasrd@amazon.com

\*******************************************************************/

/// \defgroup contracts-module Code Contracts

/// \defgroup dfcc-module Dynamic Frame Condition Checking (DFCC)
/// \ingroup contracts-module

/// \file
/// \ingroup dfcc-module
///
/// \brief Main class orchestrating the the whole program transformation
/// for function contracts with Dynamic Frame Condition Checking (DFCC)
///
/// All functions of the model are extended with a ghost parameter representing
/// a dynamic frame and all their assignments are instrumented and checked
/// against the dynamic frame parameter.
///
/// Targets specified by assigns clauses and frees clauses of the contracts
/// are reified into dynamic data structures built by ghost code embedded in the
/// program and are propagated through function calls and function pointer calls
/// as ghost call arguments.

#ifndef CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_H
#define CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_H

#include <util/exception_utils.h>
#include <util/irep.h>
#include <util/message.h>

#include "dfcc_contract_clauses_codegen.h"
#include "dfcc_contract_handler.h"
#include "dfcc_instrument.h"
#include "dfcc_library.h"
#include "dfcc_lift_memory_predicates.h"
#include "dfcc_spec_functions.h"
#include "dfcc_swap_and_wrap.h"

#include <map>
#include <set>

class goto_modelt;
class optionst;

#define FLAG_DFCC "dfcc"
#define OPT_DFCC "(" FLAG_DFCC "):"

#define HELP_DFCC                                                              \
  " {y--dfcc} {uharness} \t "                                                  \
  "activate dynamic frame condition checking for contracts using the given "   \
  "harness as entry point\n"

#define FLAG_ALWAYS_USE_FUNCTION_CONTRACTS "always-use-function-contracts"
#define OPT_ALWAYS_USE_FUNCTION_CONTRACTS                                      \
  "(" FLAG_ALWAYS_USE_FUNCTION_CONTRACTS ")"
#define HELP_ALWAYS_USE_FUNCTION_CONTRACTS                                     \
  " {y--always-use-function-contracts} \t "                                    \
  "with --dfcc, replace each reachable callee that has a contract with that "  \
  "contract; callees without contracts keep their bodies\n"

#define FLAG_ALWAYS_REQUIRE_FUNCTION_CONTRACTS                                 \
  "always-require-function-contracts"
#define OPT_ALWAYS_REQUIRE_FUNCTION_CONTRACTS                                  \
  "(" FLAG_ALWAYS_REQUIRE_FUNCTION_CONTRACTS ")"
#define HELP_ALWAYS_REQUIRE_FUNCTION_CONTRACTS                                 \
  " {y--always-require-function-contracts} \t "                                \
  "like --always-use-function-contracts, but reject reachable callees "        \
  "that have a body but no contract\n"

#define FLAG_KEEP_FUNCTION_BODY "keep-function-body"
#define OPT_KEEP_FUNCTION_BODY "(" FLAG_KEEP_FUNCTION_BODY "):"
#define HELP_KEEP_FUNCTION_BODY                                                \
  " {y--keep-function-body} {ufunction} \t "                                   \
  "with --always-use-function-contracts, retain the body of {ufunction} "      \
  "(repeatable)\n"

#define FLAG_ENFORCE_CONTRACT_REC "enforce-contract-rec"
#define OPT_ENFORCE_CONTRACT_REC "(" FLAG_ENFORCE_CONTRACT_REC "):"
#define HELP_ENFORCE_CONTRACT_REC                                              \
  " {y--enforce-contract-rec} {ufunction}[{y/}{ucontract}] \t "                \
  "wrap {ufunction} with an assertion of the contract and assume recursive "   \
  "calls to "                                                                  \
  "{ufunction} satisfy the contract\n"

/// Exception thrown for bad function/contract specification pairs passed on
/// the CLI.
class invalid_function_contract_pair_exceptiont : public cprover_exception_baset
{
public:
  explicit invalid_function_contract_pair_exceptiont(
    std::string reason,
    std::string correct_format = "");

  std::string what() const override;

  std::string correct_format;
};

/// \ingroup dfcc-module
/// \brief Applies function contracts transformation to GOTO model,
/// using the dynamic frame condition checking approach.
///
/// \pre This function requires that the contract associated to function `foo`
/// exists in the symbol table as symbol `contract::foo`.
///
/// \param options CLI options (used to lookup options for language config when
/// re-defining the model's entry point, and to select contract replacements
/// with `--always-use-function-contracts`,
/// `--always-require-function-contracts` and `--keep-function-body`)
/// \param goto_model GOTO model to transform
/// \param harness_id proof harness name, must be the entry point of the model
/// \param to_check function to check against its contract
/// \param allow_recursive_calls Allow the checked function to be recursive
/// \param to_replace set of functions to replace with their contract; the
/// selection requested by \p options adds to it
/// \param loop_contract_config configuration for applying loop contracts
/// \param to_exclude_from_nondet_static set of symbols to exclude when havocing
/// static program symbols.
/// \param message_handler used for debug/warning/error messages
void dfcc(
  const optionst &options,
  goto_modelt &goto_model,
  const irep_idt &harness_id,
  const std::optional<irep_idt> &to_check,
  const bool allow_recursive_calls,
  const std::set<irep_idt> &to_replace,
  const loop_contract_configt loop_contract_config,
  const std::set<std::string> &to_exclude_from_nondet_static,
  message_handlert &message_handler);

/// \ingroup dfcc-module
/// \brief Entry point into the contracts transformation
class dfcct
{
public:
  /// Class constructor
  /// \param options CLI options (used to lookup options for language config
  /// when re-defining the model's entry point, and to select contract
  /// replacements)
  /// \param goto_model GOTO model to transform
  /// \param harness_id Proof harness name, must be the entry point of the model
  /// \param to_check (function,contract) pair for contract checking
  /// \param allow_recursive_calls Allow the checked function to be recursive
  /// \param to_replace functions-to-contract mapping for replacement; the
  /// selection requested by \p options adds to it
  /// \param loop_contract_config configuration for applying loop contracts
  /// \param message_handler used for debug/warning/error messages
  /// \param to_exclude_from_nondet_static set of symbols to exclude when
  dfcct(
    const optionst &options,
    goto_modelt &goto_model,
    const irep_idt &harness_id,
    const std::optional<std::pair<irep_idt, irep_idt>> &to_check,
    const bool allow_recursive_calls,
    const std::map<irep_idt, irep_idt> &to_replace,
    const loop_contract_configt loop_contract_config,
    message_handlert &message_handler,
    const std::set<std::string> &to_exclude_from_nondet_static);

  /// Applies function contracts and loop contracts transformation to GOTO model
  /// using the dynamic frame condition checking approach.
  ///
  /// Functions to check/replace are explicitly mapped to contracts.
  /// When checking function `foo` against contract `bar`, we require the
  /// actual contract symbol to exist as `contract::bar` in the symbol table.
  ///
  /// Transformation steps:
  /// - if requested, select contract replacements by following calls from
  /// the harness and checked function.
  /// - check preconditions on existence and absence of clash between harness,
  /// functions and contract symbols parameters.
  /// - link the goto model to the standard library
  /// - instrument the harness function.
  /// - partition function symbols of the model into
  ///   - `contract::` symbols
  ///   - assigns/frees clause specification functions (not instrumented)
  ///   - all other functions (instrumented)
  /// - swap-and-wrap/instrument functions to check with their contract
  /// - swap-and-wrap/instrument functions to replace with their contract
  /// - swap-and-wrap all discovered function pointer contracts with themselves
  ///   (replacement mode)
  /// - instrument all remaining functions GOTO model
  /// - (this includes standard library functions).
  /// - specialise the instrumentation functions by unwinding loops they contain
  /// to the maximum size of any assigns clause involved in the model.
  ///
  /// Instruction numbering: between the steps, the location, target and loop
  /// numbers and the incoming edges that `goto_functionst::update()`
  /// computes are valid in every function body, and location numbers are
  /// unique in the program. Within a step, this holds for every body that the
  /// step is not changing. After linking the libraries the whole program is
  /// numbered once. From then on, each body that the transformation creates
  /// or changes is renumbered with `goto_functionst::update(goto_programt &)`
  /// once it has finished changing that body. That overload takes fresh
  /// location numbers from the counter of the model, so the other bodies keep
  /// valid numbers. Renumbering the whole program after each function would
  /// instead cost time quadratic in the number of functions.
  /// \ref check_numbering checks the invariant after each step up to and
  /// including the instrumentation of the remaining functions. The whole
  /// program is renumbered after that step and after each later one.
  void transform_goto_model();

protected:
  const optionst &options;
  goto_modelt &goto_model;
  const irep_idt &harness_id;
  const std::optional<std::pair<irep_idt, irep_idt>> &to_check;
  const bool allow_recursive_calls;
  std::map<irep_idt, irep_idt> to_replace;
  const loop_contract_configt loop_contract_config;
  const std::set<std::string> &to_exclude_from_nondet_static;
  message_handlert &message_handler;
  messaget log;

  // Singletons that hold the global state of the program transformation
  // (caches etc.)
  dfcc_libraryt library;
  namespacet ns;
  dfcc_spec_functionst spec_functions;
  dfcc_contract_clauses_codegent contract_clauses_codegen;
  dfcc_instrumentt instrument;
  dfcc_lift_memory_predicatest memory_predicates;
  dfcc_contract_handlert contract_handler;
  dfcc_swap_and_wrapt swap_and_wrap;

  // partition the set of functions of the goto_model
  std::set<irep_idt> pure_contract_symbols;
  std::set<irep_idt> other_symbols;
  std::set<irep_idt> function_pointer_contracts;

  /// Validate body exceptions and collect them with the harness and checked
  /// function, whose bodies must also be retained.
  std::set<irep_idt> get_functions_to_keep() const;

  /// Select contract replacements by following calls through retained bodies.
  /// A callee with a body but no contract keeps its body and is followed; with
  /// `--always-require-function-contracts` it is an error.
  /// Do not inspect the bodies of replaced functions or contract expressions.
  void select_contract_replacements();

  /// With `--always-use-function-contracts`, warn if `remove_unused_functions`
  /// has removed the checked function. This happens when every call path from
  /// the harness to it passes through a function replaced by its contract, and
  /// then its contract is not checked.
  void warn_if_checked_function_unreachable() const;

  /// Checks preconditions on arguments of \ref transform_goto_model.
  ///
  /// The preconditions are:
  /// - The harness function exists in the model and has a body,
  /// - The model's entry point is the harness function,
  /// - The harness function is distinct from any checked or replaced function,
  /// - The harness function is distinct from any contract,
  /// - All function to check exist and have a body available,
  /// - All function to replace exist (body is not necessary),
  /// - All contracts to check or replace exist as pure contract symbols,
  /// - The checked function cannot be also replaced,
  /// - compiler built-ins or `__CPROVER_*` functions cannot be checked against
  /// a contract (because they cannot be instrumented),
  /// - all symbols of `to_exclude_from_nondet_static` exist in the model.
  void check_transform_goto_model_preconditions();

  /// Partitions the function symbols of the symbol table into pure contracts
  /// and other function symbols. The latter are the functions that are
  /// reachable from the entry point or from the clauses of a contract.
  void partition_function_symbols(
    std::set<irep_idt> &pure_contract_symbols,
    std::set<irep_idt> &other_symbols);

  void link_model_and_load_dfcc_library();
  void instrument_harness_function();
  void lift_memory_predicates();
  void wrap_checked_function();
  void wrap_replaced_functions();
  void wrap_discovered_function_pointer_contracts();
  void instrument_other_functions();

  /// \brief Re-initialise the GOTO model.
  ///
  /// \details
  /// The new entry point must be the proof harness function specified for
  /// instrumentation.
  ///
  /// The "initialize" (aka INITIALIZE_FUNCTION) is the function that assigns
  /// initial values to all statics of the model;
  ///
  /// The initialize function must do the following:
  /// - assign a nondet value to all statics of the user program
  /// - assign the specified initial value to all instrumentation statics
  /// - add an entry in the static unbounded map of instrumented functions
  /// for each instrumented function
  ///
  /// A call to `nondet_static` will re-generate the initialize function with
  /// nondet values. The instrumentation statics will not get nondet initialised
  /// by virtue of being tagged with ID_C_no_nondet_initialization.
  ///
  /// However, nondet_static expects instructions to be either function calls
  /// or assignments with a symbol_exprt LHS.
  /// Since entries for the instrumented function maps are not symbol_exprts but
  /// index_exprts they need to be moved to the harness function.
  ///
  /// The "start" function (aka goto_functionst::entry_point()) is the
  /// function from which SymEx starts.
  ///
  /// The start function must do the following:
  /// - call the initialize function,
  /// - generate nondet values for the arguments of the proof harness function
  /// - call the harness function with said nondet arguments
  ///
  /// All of which can be done using a call to `generate_ansi_c_start_function`,
  /// assuming the initialize function is already available in the symbol table.
  ///
  /// So we do the following:
  /// - regenerate the "initialize" function
  /// - call nondet_static
  /// - add extra instructions at the end of the harness function for the
  /// instrumented functions map
  /// - call generate_ansi_c_start_function
  /// Make all user-defined statics nondet.
  /// Other statics added by the instrumentation will be unaffected because they
  /// are tagged with ID_C_no_nondet_initialization when created
  /// Update statics and static function maps
  void reinitialize_model();

  /// Checks that every function body of the model has valid instruction
  /// numbers, as computed by `goto_functionst::update`. DFCC keeps this
  /// invariant between its stages, see \ref transform_goto_model.
  ///
  /// A violation is a bug in the transformation, not in the user's program, so
  /// it is reported as a failed invariant.
  ///
  /// \param stage name of the stage that has just finished, for the diagnostics
  void check_numbering(const std::string &stage) const;
};

#endif
