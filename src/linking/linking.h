/*******************************************************************\

Module: ANSI-C Linking

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// ANSI-C Linking

#ifndef CPROVER_LINKING_LINKING_H
#define CPROVER_LINKING_LINKING_H

#include <util/replace_symbol.h>

class message_handlert;
class symbol_table_baset;

/// Merges the symbol table \p new_symbol_table into \p dest_symbol_table,
/// renaming symbols from \p new_symbol_table when necessary.
/// Section-renamed symbols are linked as in \ref link_section_renamed_symbols.
/// \return True, iff linking failed with unresolvable conflicts.
bool linking(
  symbol_table_baset &dest_symbol_table,
  const symbol_table_baset &new_symbol_table,
  message_handlert &message_handler);

/// Link the functions and objects that \p symbol_table declares both by
/// their name, `base`, and by the name `section$$base` that the C front end
/// gives a function or object declared with a section attribute: replace the
/// declarations by the definition (or, without a definition, by the first
/// section-renamed declaration), as well as weak definitions by a definition
/// that is not weak, in the values and types of all symbols, and remove the
/// replaced symbols. Run this once linking is complete, as a declaration in
/// one translation unit and a definition in another may be linked in either
/// order.
/// \param symbol_table: the linked symbol table
/// \param file_local: whether \p symbol_table is that of a single translation
///   unit, whose static functions and objects are to be linked as well
/// \return a map from the identifiers of the removed symbols to the symbol
///   expressions that replace them, for goto functions that refer to them
replace_symbolt::expr_mapt link_section_renamed_symbols(
  symbol_table_baset &symbol_table,
  bool file_local = false);

#endif // CPROVER_LINKING_LINKING_H
