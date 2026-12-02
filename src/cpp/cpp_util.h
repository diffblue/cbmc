/*******************************************************************\

Module:

Author:

\*******************************************************************/


#ifndef CPROVER_CPP_CPP_UTIL_H
#define CPROVER_CPP_CPP_UTIL_H

#include <util/std_expr.h>

class symbolt;

symbol_exprt cpp_symbol_expr(const symbolt &symbol);

/// The first name component of the type name in the (parse-tree) type
/// \p type of a function parameter (pack) declaration: `Ts' for the
/// decl-specifier types of `Ts &...', `const Ts &...' and `Ts const *...'
/// (N5008 [temp.variadic]/5: the pack expanded by such a declaration is named
/// in its pattern).  Specifiers without a sub-tree (cv-qualifiers) are skipped.
/// \return the identifier, or the empty identifier if \p type names no type
irep_idt leading_type_name_identifier(const irept &type);

#endif // CPROVER_CPP_CPP_UTIL_H
