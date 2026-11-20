/*******************************************************************\

Module: Field-sensitive SSA

Author: Michael Tautschnig

\*******************************************************************/

#ifndef CPROVER_GOTO_SYMEX_FIELD_SENSITIVITY_H
#define CPROVER_GOTO_SYMEX_FIELD_SENSITIVITY_H

#include <util/ssa_expr.h>
#include <util/std_types.h>

#include <optional>

class byte_extract_exprt;
class namespacet;
class goto_symex_statet;
class symex_targett;
class value_sett;
class union_typet;

class field_sensitive_ssa_exprt : public exprt
{
public:
  field_sensitive_ssa_exprt(const ssa_exprt &ssa, exprt::operandst &&fields)
    : exprt(ID_field_sensitive_ssa, ssa.type(), std::move(fields))
  {
    add(ID_expression, ssa);
  }

  const ssa_exprt &get_object_ssa() const
  {
    return static_cast<const ssa_exprt &>(find(ID_expression));
  }
};

template <>
inline bool can_cast_expr<field_sensitive_ssa_exprt>(const exprt &base)
{
  return base.id() == ID_field_sensitive_ssa;
}

inline const field_sensitive_ssa_exprt &
to_field_sensitive_ssa_expr(const exprt &expr)
{
  PRECONDITION(expr.id() == ID_field_sensitive_ssa);
  const field_sensitive_ssa_exprt &ret =
    static_cast<const field_sensitive_ssa_exprt &>(expr);
  return ret;
}

inline field_sensitive_ssa_exprt &to_field_sensitive_ssa_expr(exprt &expr)
{
  PRECONDITION(expr.id() == ID_field_sensitive_ssa);
  field_sensitive_ssa_exprt &ret =
    static_cast<field_sensitive_ssa_exprt &>(expr);
  return ret;
}

/// Control granularity of object accesses
///
/// [Field sensitivity](\ref field_sensitivityt) is a transformation of the
/// instructions goto-program which mainly replaces some expressions by symbols
/// but can also add assignments to the target equations produced by symbolic
/// execution.
/// The main goal of this transformation is to allow more constants to be
/// propagated during symbolic execution.
/// Note that field sensitivity is not applied as a single pass over the
/// whole goto program but instead applied as the symbolic execution unfolds.
///
/// On a high level, field sensitivity replaces member operators, and array
/// accesses with atomic symbols representing a field when possible.
/// In cases where this is not immediately possible, like struct assignments,
/// some things need to be added.
/// The possible cases are described below.
///
/// ### Member access
/// A member expression `struct_expr.field_name` is replaced by the
/// symbol `struct_expr..field_name`; note the use of `..` to visually
/// distinguish the symbol from the member expression. This is valid for
/// both lvalues and rvalues. See \ref field_sensitivityt::apply.
///
/// ### Symbols representing structs
/// In an rvalue, a symbol struct_expr which has a struct type with fields
/// field1, field2, etc, will be replaced by
/// `{struct_expr..field_name1; struct_expr..field_name2; …}`.
/// See \ref field_sensitivityt::get_fields.
///
/// ### Assignment to a struct
/// When the symbol is on the left-hand-side, for instance for an assignment
/// `struct_expr = other_struct`, the assignment is replaced by a sequence
/// of assignments:
/// `struct_expr..field_name1 = other_struct..field_name1;`
/// `struct_expr..field_name2 = other_struct..field_name2;` etc.
/// See \ref field_sensitivityt::field_assignments.
///
/// ### Array access
/// An index expression `array[index]` when index is constant and array has
/// constant size is replaced by the symbol `array[[index]]`; note the use
/// of `[[` and `]]` to visually distinguish the symbol from the index
/// expression.
/// When `index` is not a constant, `array[index]` is replaced by
///  `{array[[0]]; array[[1]]; …index]`.
/// Note that this process does not apply to arrays whose size is not constant,
/// and arrays whose size exceed the bound \c max_field_sensitivity_array_size.
/// See \ref field_sensitivityt::apply.
///
/// ### Symbols representing arrays
/// In an rvalue, a symbol `array` which has array type will be replaced by
/// `{array[[0]]; array[[1]]; …}[index]`.
/// See \ref field_sensitivityt::get_fields.
///
/// ### Assignment to an array
/// When the array symbol is on the left-hand-side, for instance for
/// an assignment `array = other_array`, the assignment is replaced by a
/// sequence of assignments:
/// `array[[0]] = other_array[[0]]`;
/// `array[[1]] = other_array[[1]]`; etc.
/// See \ref field_sensitivityt::field_assignments.
class field_sensitivityt
{
public:
  /// \param max_array_size: maximum size for which field sensitivity will be
  ///   applied to array cells
  /// \param should_simplify: simplify expressions
  /// \param language_mode: mode of the language that expressions belong to.
  field_sensitivityt(
    std::size_t max_array_size,
    bool should_simplify,
    irep_idt language_mode)
    : max_field_sensitivity_array_size(max_array_size),
      should_simplify(should_simplify),
      language_mode(language_mode)
  {
  }

  /// Assign to the individual fields of a non-expanded symbol \p lhs. This is
  /// required whenever prior steps have updated the full object rather than
  /// individual fields, e.g., in case of assignments to an array at an unknown
  /// index.
  /// \param ns: a namespace to resolve type symbols/tag types
  /// \param state: symbolic execution state
  /// \param lhs: non-expanded symbol
  /// \param rhs: right-hand-side value that was used in the preceding update of
  ///   the full object
  /// \param target: symbolic execution equation store
  /// \param allow_pointer_unsoundness: allow pointer unsoundness
  void field_assignments(
    const namespacet &ns,
    goto_symex_statet &state,
    const ssa_exprt &lhs,
    const exprt &rhs,
    symex_targett &target,
    bool allow_pointer_unsoundness) const;

  /// Turn an expression \p expr into a field-sensitive SSA expression.
  /// Field-sensitive SSA expressions have individual symbols for each
  /// component. While the exact granularity is an implementation detail,
  /// possible implementations translate a struct-typed symbol into a struct of
  /// member expressions, or an array-typed symbol into an array of index
  /// expressions. Such expansions are not possible when the symbol is to be
  /// written to (i.e., \p write is true); in such a case only translations from
  /// existing member or index expressions into symbols are performed.
  /// \param ns: a namespace to resolve type symbols/tag types
  /// \param [in,out] state: symbolic execution state
  /// \param expr: an expression to be (recursively) transformed.
  /// \param write: set to true if the expression is to be used as an lvalue.
  /// \return the transformed expression
  [[nodiscard]] exprt
  apply(const namespacet &ns, goto_symex_statet &state, exprt expr, bool write)
    const;
  /// \copydoc apply(const namespacet&,goto_symex_statet&,exprt,bool) const
  [[nodiscard]] exprt apply(
    const namespacet &ns,
    goto_symex_statet &state,
    ssa_exprt expr,
    bool write) const;

  /// Compute an expression representing the individual components of a
  /// field-sensitive SSA representation of \p ssa_expr. When
  /// \p disjoined_fields_only is false, the resulting expression must be
  /// handled with care as it will have multiple operands but empty `id()`.
  /// \param ns: a namespace to resolve type symbols/tag types
  /// \param [in,out] state: symbolic execution state
  /// \param ssa_expr: the expression to evaluate
  /// \param disjoined_fields_only: whether to expand unions (`false`) or not
  ///   (`true`)
  /// \param unions_through_widest_member: when \p disjoined_fields_only is
  ///   true, whether to represent a union by the fields of its widest member,
  ///   which is how a union is read, or by the symbol for the union as a whole
  /// \return Expanded expression; for example, for a \p ssa_expr of some struct
  ///   type, a `struct_exprt` with each component now being an SSA expression
  ///   is built.
  [[nodiscard]] exprt get_fields(
    const namespacet &ns,
    goto_symex_statet &state,
    const ssa_exprt &ssa_expr,
    bool disjoined_fields_only,
    bool unions_through_widest_member = true) const;

  /// Field sensitivity keeps symbols for the fields of each member of a union
  /// (and for the union as a whole), which assignments to the union keep
  /// consistent. A declaration, however, yields unconstrained values for all
  /// of these, while reads of the union may use the fields of any member that
  /// covers the bytes being read. For each union in \p fields, the fields of a
  /// declared object, assign the fields of all members other than the widest
  /// one the corresponding bytes of the widest member, whose fields also
  /// represent the union when it is read as a whole (see get_fields).
  /// \param ns: a namespace to resolve type symbols/tag types
  /// \param [in,out] state: symbolic execution state
  /// \param fields: the result of get_fields (with \p disjoined_fields_only
  ///   set to false) for the L1 symbol of the declared object, or a part
  ///   thereof
  /// \param target: symbolic execution equation store
  /// \param allow_pointer_unsoundness: allow pointer unsoundness
  void initialize_union_members(
    const namespacet &ns,
    goto_symex_statet &state,
    const exprt &fields,
    symex_targett &target,
    bool allow_pointer_unsoundness) const;

  /// Determine whether \p expr would translate to an atomic SSA expression
  /// (returns false) or a composite object made of several SSA expressions as
  /// components (such as a struct with each member becoming an individual SSA
  /// expression, return true in this case).
  /// \param expr: the expression to evaluate
  /// \param disjoined_fields_only: whether to expand unions (`false`) or not
  ///   (`true`)
  /// \return False, if and only if, \p expr would be a single field-sensitive
  /// SSA expression.
  [[nodiscard]] bool
  is_divisible(const ssa_exprt &expr, bool disjoined_fields_only) const;

private:
  /// Assign each of the fields in \p fields the part of \p value it
  /// represents. Only the fields are assigned, not the symbols of structs,
  /// unions, and arrays as a whole, which are not read.
  /// \param ns: a namespace to resolve type symbols/tag types
  /// \param [in,out] state: symbolic execution state
  /// \param fields: the result of get_fields (with \p disjoined_fields_only
  ///   set to false) for an L1 symbol, or a part thereof
  /// \param value: the L2 value of the object that \p fields represents
  /// \param target: symbolic execution equation store
  /// \param allow_pointer_unsoundness: allow pointer unsoundness
  void assign_fields(
    const namespacet &ns,
    goto_symex_statet &state,
    const exprt &fields,
    const exprt &value,
    symex_targett &target,
    bool allow_pointer_unsoundness) const;

  /// Represent the value of a union \p ssa_expr, read as a whole, by the
  /// fields of its widest member. These are consistent with the fields of the
  /// other members (see initialize_union_members), whereas the symbol for the
  /// union as a whole need not be, as a declaration leaves it unconstrained.
  /// \return `union_exprt` of the widest member's fields, or, if the widest
  ///   member is smaller than the union, a `byte_update_exprt` of the union
  ///   with these fields; an empty optional if the union has no members or
  ///   its size is not known
  std::optional<exprt> union_value_from_widest_member(
    const namespacet &ns,
    goto_symex_statet &state,
    const ssa_exprt &ssa_expr) const;

  const std::size_t max_field_sensitivity_array_size;

  const bool should_simplify;
  const irep_idt language_mode;

  void field_assignments_rec(
    const namespacet &ns,
    goto_symex_statet &state,
    const exprt &lhs_fs,
    const exprt &ssa_rhs,
    symex_targett &target,
    bool allow_pointer_unsoundness) const;

  [[nodiscard]] exprt simplify_opt(
    exprt e,
    const value_sett &value_set,
    const namespacet &ns) const;

  /// \copydoc apply(const namespacet&,goto_symex_statet&,exprt,bool) const
  [[nodiscard]] exprt apply_byte_extract(
    const namespacet &ns,
    goto_symex_statet &state,
    const byte_extract_exprt &expr,
    bool write) const;

  /// Rewrite \p be, a byte_extract from a union of type \p union_type, to a
  /// byte_extract from a member that is as wide as the union, and apply field
  /// sensitivity to it. Every assignment to the union writes each member (see
  /// field_assignments_rec), so such a member holds all bytes of the union.
  /// Among several such members, a byte array (an array of an integer type
  /// as wide as a byte of \p be) is preferred, as the simplifier can
  /// combine the elements that are read into the value written.
  /// \return the rewritten expression, or an empty optional if no member is
  ///   as wide as the union
  [[nodiscard]] std::optional<exprt> apply_byte_extract_through_full_member(
    const namespacet &ns,
    goto_symex_statet &state,
    const byte_extract_exprt &be,
    const union_typet &union_type,
    bool write) const;

  /// Rewrite \p be, a byte_extract at a constant offset from an SSA
  /// expression of union type, to the subexpression of the member \p
  /// component that has the extracted type at that offset, and apply field
  /// sensitivity to the part of it that is an SSA expression.
  /// \return the rewritten expression, or an empty optional if \p component
  ///   has no such subexpression
  [[nodiscard]] std::optional<exprt> apply_byte_extract_through_member(
    const namespacet &ns,
    goto_symex_statet &state,
    const byte_extract_exprt &be,
    const struct_union_typet::componentt &component,
    bool write) const;
};

#endif // CPROVER_GOTO_SYMEX_FIELD_SENSITIVITY_H
