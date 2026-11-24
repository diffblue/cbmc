/*******************************************************************\

Module: ANSI-C Linking

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Linking

#ifndef CPROVER_LINKING_LINKING_H
#define CPROVER_LINKING_LINKING_H

class message_handlert;
class namespacet;
class symbol_table_baset;
class typet;

/// Merges the symbol table \p new_symbol_table into \p dest_symbol_table,
/// renaming symbols from \p new_symbol_table when necessary.
/// \return True, iff linking failed with unresolvable conflicts.
bool linking(
  symbol_table_baset &dest_symbol_table,
  const symbol_table_baset &new_symbol_table,
  message_handlert &message_handler);

/// Calling a function through a declaration whose return type is void when
/// the definition has a non-void return type, or the other way round, is
/// undefined behaviour (C11 6.5.2.2p9), but C compilers and linkers accept
/// such programs. The call is executed as usual if the non-void return type
/// is a scalar type, which is returned in registers: then only a result that
/// the caller uses of a function that returns void is undefined. Structs,
/// unions, arrays, vectors and complex numbers, however, may be returned
/// through memory that the caller provides, which changes how the arguments
/// are passed.
/// \return True if, and only if, one of \p return_type1 and \p return_type2
///   is void and the other one is a scalar type.
bool is_void_and_scalar_return_type(
  const typet &return_type1,
  const typet &return_type2,
  const namespacet &ns);

#endif // CPROVER_LINKING_LINKING_H
