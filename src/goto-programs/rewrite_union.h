/*******************************************************************\

Module: Symbolic Execution

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Symbolic Execution

#ifndef CPROVER_GOTO_PROGRAMS_REWRITE_UNION_H
#define CPROVER_GOTO_PROGRAMS_REWRITE_UNION_H

#include <goto-programs/goto_functions.h>

class exprt;
class goto_modelt;

void rewrite_union(exprt &);
void rewrite_union(goto_functionst::goto_functiont &);
void rewrite_union(goto_functionst &);
void rewrite_union(goto_modelt &);

void restore_union(exprt &, const namespacet &);

/// Determine whether \p expr is an access to a union member, as
/// \ref rewrite_union replaces `u.m` by a byte extract at offset zero from `u`.
/// \param expr: expression to inspect
/// \return True if, and only if, \p expr is a byte extract at offset zero
///   from an object of union type.
bool is_union_member_byte_extract(const exprt &expr);

#endif // CPROVER_GOTO_PROGRAMS_REWRITE_UNION_H
