/*******************************************************************\

Module: ANSI-C Linking

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Index of the symbols that the initializers of a symbol table refer to

#ifndef CPROVER_LINKING_INITIALIZER_REFERENCES_H
#define CPROVER_LINKING_INITIALIZER_REFERENCES_H

#include <util/expr.h>

#include <unordered_map>
#include <unordered_set>
#include <vector>

class symbol_table_baset;
class symbolt;

/// For the symbols of a symbol table that have a value (the initializers of
/// objects, and the values of functions), the identifiers of the symbols that
/// the values refer to, indexed by the identifier referred to.
///
/// Each step of linking goto models into a program one at a time, as goto-cc
/// does, applies the type changes of the symbols it links to the values of
/// the program linked so far (see linkingt::copy_symbols). With this index,
/// that step only visits the values that refer to a symbol whose type
/// changed, instead of every symbol of the program linked so far, which made
/// linking N goto models take time quadratic in N.
///
/// The index may record more symbols for an identifier than refer to it (a
/// value that changed or a symbol that was removed or renamed since), but
/// never fewer: linkingt records the symbols each linking step adds or
/// changes. It is only valid as long as the values of the symbol table are
/// changed by linking alone.
class initializer_referencest
{
public:
  /// Whether \ref build has been called.
  bool is_built() const
  {
    return built;
  }

  /// Record the references of the values of all symbols of \p symbol_table.
  void build(const symbol_table_baset &symbol_table);

  /// Record the references of the value of \p symbol, unless that value has
  /// been recorded before. Values that are not initializers (see
  /// \ref is_initializer) are ignored.
  void record(const symbolt &symbol);

  /// Take note that the symbols referring to \p old_identifier now refer to
  /// \p new_identifier, as linking renamed the symbol.
  void rename(const irep_idt &old_identifier, const irep_idt &new_identifier);

  /// Add the identifiers of the symbols whose values may refer to the symbol
  /// \p identifier to \p dest.
  void referring_symbols(
    const irep_idt &identifier,
    std::unordered_set<irep_idt> &dest) const;

  /// Whether linking applies type updates to the value of \p symbol: whether
  /// it is an object or function with a value.
  static bool is_initializer(const symbolt &symbol);

private:
  bool built = false;

  /// The identifiers of the symbols whose values refer to a symbol, by the
  /// identifier of that symbol.
  std::unordered_map<irep_idt, std::vector<irep_idt>> referrers;

  /// The values whose references have been recorded, by the identifier of
  /// their symbol. Holding a copy of each value keeps its irep shared, so that
  /// any change of the symbol's value makes it a different irep (and the
  /// comparison in \ref record a pointer comparison).
  std::unordered_map<irep_idt, exprt> recorded_values;
};

#endif // CPROVER_LINKING_INITIALIZER_REFERENCES_H
