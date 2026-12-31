/*******************************************************************\

Module: Variant of simplify_exprt that uses a value_sett

Author: Michael Tautschnig

\*******************************************************************/

#ifndef CPROVER_GOTO_SYMEX_SIMPLIFY_EXPR_WITH_VALUE_SET_H
#define CPROVER_GOTO_SYMEX_SIMPLIFY_EXPR_WITH_VALUE_SET_H

#include <util/simplify_expr_class.h>

#include <util/irep_hash.h>

#include <unordered_map>
#include <vector>

class ssa_exprt;
class value_sett;

/// A simplifier that also uses the value sets of pointer symbols. An instance
/// remembers the value sets it has looked up, so the value set it was
/// constructed with must not change while the instance is in use: construct
/// one per simplification.
class simplify_expr_with_value_sett : public simplify_exprt
{
public:
  simplify_expr_with_value_sett(
    const value_sett &_vs,
    const irep_idt &_mode,
    const namespacet &_ns)
    : simplify_exprt(_ns), value_set(_vs), language_mode(_mode)
  {
  }

  [[nodiscard]] resultt<>
  simplify_inequality(const binary_relation_exprt &) override;
  /// When all candidates in the value set have the same offset we can replace a
  /// pointer_offset expression by the offset value found in the value set.
  [[nodiscard]] resultt<>
  simplify_inequality_pointer_object(const binary_relation_exprt &) override;
  [[nodiscard]] resultt<>
  simplify_pointer_offset(const pointer_offset_exprt &) override;

  /// The value set of a pointer symbol, as pointer comparisons use it.
  struct value_set_elementst
  {
    /// The elements, as value_sett::get_value_set returns them.
    std::vector<exprt> elements;
    /// True if an element is unknown or invalid, is a failed symbol or has an
    /// unknown offset, in which case \ref by_root_object is empty.
    bool unknown = false;
    /// The indices in \ref elements of the elements with each root object.
    std::unordered_map<exprt, std::vector<std::size_t>, irep_hash>
      by_root_object;
  };

protected:
  const value_sett &value_set;
  const irep_idt language_mode;

  /// The value set of the L1 version of \p ssa_symbol_expr. It is looked up
  /// once per instance: a dereference of a pointer that may point to N
  /// objects is a case split that compares the pointer with the address of
  /// each of them, and the simplifier sees all N comparisons, so looking the
  /// value set up for each comparison made a single simplification cost
  /// O(N^2) element conversions.
  const value_set_elementst &
  get_value_set_elements(const ssa_exprt &ssa_symbol_expr);

  /// The value sets that \ref get_value_set_elements looked up, by the L1
  /// identifier of the symbol.
  std::unordered_map<irep_idt, value_set_elementst> value_set_cache;
};

#endif // CPROVER_GOTO_SYMEX_SIMPLIFY_EXPR_WITH_VALUE_SET_H
