/*******************************************************************\

Module: Dynamic frame condition checking

Author: Remi Delmas, delmasrd@amazon.com

Date: March 2023

\*******************************************************************/

/// \file

#ifndef CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_IS_CPROVER_SYMBOL_H
#define CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_IS_CPROVER_SYMBOL_H

#include <util/irep.h>

/// Returns `true` iff id is one of the known CPROVER functions or starts with
/// `__VERIFIER` or `nondet`.
bool dfcc_is_cprover_function_symbol(const irep_idt &id);

/// Base names of the static flags that DFCC creates for the wrapper of each
/// function checked against its contract (see dfcc_swap_and_wrapt).
#define DFCC_CONTRACT_CHECK_IN_PROGRESS "__contract_check_in_progress"
#define DFCC_CONTRACT_CHECKED_ONCE "__contract_checked_once"

/// Returns `true` iff the symbol is one of the known CPROVER static
/// instrumentation variables, ends with `$object` and represents an
/// auto-generated object following a pointer dereference, or is one of the
/// static flags of DFCC's contract wrappers. Loops neither havoc nor check
/// these variables.
bool dfcc_is_cprover_static_symbol(const irep_idt &id);

/// Returns `true` iff the symbol is one of the CPROVER pointer predicates
bool dfcc_is_cprover_pointer_predicate(const irep_idt &id);

#endif
