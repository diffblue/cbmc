/*******************************************************************\

Module: Assertions that Symbolic Execution Adds

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// The assertions that symbolic execution adds to those of the goto program:
/// unwinding assertions of loops and recursions, and the assertion that a
/// called function has a body (see set_properties.h for their identifiers and
/// descriptions)

#ifndef CPROVER_GOTO_SYMEX_SYMEX_ASSERTIONS_H
#define CPROVER_GOTO_SYMEX_SYMEX_ASSERTIONS_H

#include <goto-programs/goto_program.h>

#include <map>

class goto_functionst;
class namespacet;
struct symex_configt;

/// An assertion that symbolic execution may add at an instruction of the goto
/// program
struct symex_assertiont
{
  /// The function whose body contains \ref site
  irep_idt function_id;

  /// The instruction at which symbolic execution adds the assertion: the
  /// backward goto that closes a loop, or a function call
  goto_programt::const_targett site;

  /// The assertion as an ASSERT instruction: its source location is that of
  /// \ref site, with the property identifier, class and description of the
  /// assertion
  goto_programt::instructiont assertion;
};

/// The assertions that symbolic execution may add to those of
/// \p goto_functions, by property identifier: the unwinding assertion of each
/// loop, the unwinding assertion of each recursive function and, for each
/// function that calls a function without a body, the assertion that the call
/// is not reachable.  Symbolic execution adds such an assertion only where it
/// stops unwinding (with a bound such as `--unwind`), or reaches the call.
/// Loops that symbolic execution replaces by an assumption (see
/// \ref symex_configt::self_loops_to_assumptions) have no unwinding assertion.
/// \param goto_functions: the program, after function pointer removal
/// \param ns: namespace of the program
/// \param config: configuration of symbolic execution; there are no such
///   assertions unless \ref symex_configt::unwinding_assertions is set
/// \return the assertions; where several sites have the same identifier (such
///   as two calls of a function without a body), the first site, in the order
///   of \ref goto_functionst::sorted and of the instructions, stands for all
std::map<irep_idt, symex_assertiont> potential_symex_assertions(
  const goto_functionst &goto_functions,
  const namespacet &ns,
  const symex_configt &config);

/// The assertions of \p symex_assertions as ASSERT instructions, one goto
/// program per function, in the order of their sites
std::map<irep_idt, goto_programt>
as_goto_programs(const std::map<irep_idt, symex_assertiont> &symex_assertions);

#endif // CPROVER_GOTO_SYMEX_SYMEX_ASSERTIONS_H
