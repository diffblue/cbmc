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

class code_typet;
class symbol_table_baset;

/// A variant of \ref replace_symbolt that does not require types to match, but
/// instead inserts conversions as needed when replacing one symbol by another:
/// of arguments and return values at calls of functions whose type changed,
/// and of objects whose type changed.
class casting_replace_symbolt : public replace_symbolt
{
public:
  /// \param symbol_table: the symbol table that holds the final types
  explicit casting_replace_symbolt(const symbol_table_baset &symbol_table)
    : ns(symbol_table)
  {
  }

  bool replace(exprt &dest) const override;

private:
  bool replace_symbol_expr(symbol_exprt &dest) const override;

  exprt convert_value(exprt src, const typet &type) const;

  void convert_arguments(
    exprt::operandst &arguments,
    const code_typet &callee_type) const;

  const namespacet ns;
};

#endif // CPROVER_LINKING_CASTING_REPLACE_SYMBOL_H
