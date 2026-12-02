/*******************************************************************\

Module: ANSI-C Linking

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// ANSI-C Linking

#ifndef CPROVER_LINKING_CASTING_REPLACE_SYMBOL_H
#define CPROVER_LINKING_CASTING_REPLACE_SYMBOL_H

#include <util/namespace.h>
#include <util/replace_symbol.h>

/// A variant of \ref replace_symbolt that does not require types to match, but
/// instead inserts type casts as needed when replacing one symbol by another.
class casting_replace_symbolt : public replace_symbolt
{
public:
  /// \param symbol_table: the symbol table that defines the types of the
  ///   symbols to be replaced
  explicit casting_replace_symbolt(const symbol_table_baset &symbol_table)
    : ns(symbol_table)
  {
  }

  bool replace(exprt &dest) const override;

private:
  namespacet ns;

  bool replace_symbol_expr(symbol_exprt &dest) const override;
};

/// The conversion of \p value, the value of a function call or an object
/// whose type a declaration in another translation unit gives as \p type: a
/// reinterpretation of the object representation for layout-compatible
/// structs (see layout_compatible_structs), a type cast otherwise.
exprt convert_linked_value(
  const exprt &value,
  const typet &type,
  const namespacet &ns);

#endif // CPROVER_LINKING_CASTING_REPLACE_SYMBOL_H
