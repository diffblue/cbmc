/*******************************************************************\

Module: Symex footprint log for --evaluation-order-strict-symex

Author: Iason Marmanis

\*******************************************************************/

/// \file
/// Symex footprint log for --evaluation-order-strict-symex
///
/// With --evaluation-order-strict-symex, the program contains calls that mark
/// the evaluations of each full expression and calls that ask whether an
/// access to memory conflicts with an evaluation whose order relative to the
/// current one the C standard leaves open (see
/// goto-instrument/evaluation_order_strict.h). Symex interprets these calls,
/// as it does for the shadow memory primitives:
///
/// - `__CPROVER_evaluation_order_begin()` and
///   `__CPROVER_evaluation_order_end()` open and close a *region*: one
///   evaluation of a full expression. Regions nest when a function that is
///   called within an evaluation evaluates a full expression of its own.
/// - `__CPROVER_evaluation_order_node(read, read_ordered, write,
///   write_ordered, unordered)` names the evaluation of the innermost region
///   that the code up to the next marker belongs to: the evaluations (as bit
///   masks) that its reads and writes are attributed to, those that they do
///   not conflict with, and those that it is unordered with.
/// - `__CPROVER_evaluation_order_access(lvalue, size, is_write,
///   may_be_pointed_to)` returns whether an access to \c size bytes of
///   \c lvalue (zero: the whole object that it is part of) is free of
///   conflicts in all open regions, and records the access in each of them.
///   \c may_be_pointed_to is false if \c lvalue is part of a variable whose
///   address the program never takes.
/// - `__CPROVER_evaluation_order_pending()` returns whether the execution is
///   within an evaluation that is unordered with others.
///
/// Each region keeps a log of the accesses of its evaluations, by the object
/// that symex resolves the access to: the same objects that a dereference of
/// the address yields. Two accesses conflict if they are to the same
/// object, their byte ranges overlap, at least one of them is a write, and
/// their evaluations are not ordered. Accesses to distinct objects are never
/// compared, and ranges at constant offsets are compared as integers, so the
/// result is a constant unless the offsets or the pointer are symbolic.
/// Accesses at offsets that are not constant are not compared pairwise,
/// which would make the formula quadratic in their number: each region has
/// a nondeterministic *witness* offset per object, and for each evaluation
/// a condition that one of its accesses at such offsets covers the byte at
/// the witness. Two ranges have a byte in common iff some value of the
/// witness is in both, and the solver chooses the witness for each property,
/// so the conflicts are the same.
///
/// Pointers that are not addresses of objects are treated as in CBMC's
/// pointer encoding and in a dereference:
/// - An integer address, such as `(int *)0x1000`, is the address of a byte
///   of the pseudo-object that a dereference turns into
///   `__CPROVER_memory`, at the integer as offset; accesses through two
///   integer addresses conflict if their byte ranges overlap.
/// - An access through a null pointer accesses no memory: it is undefined
///   in every order, and --pointer-check reports it.
/// - An access that symex cannot attribute to an object (through an
///   invalid pointer, or one that the value set does not know) is logged as
///   an access to *unknown memory*, which may be any object that a pointer
///   may point to: it is compared with the accesses to all such objects, and
///   all later accesses to them are compared with it. Variables whose
///   address the program never takes are not such objects.

#ifndef CPROVER_GOTO_SYMEX_SYMEX_EVALUATION_ORDER_H
#define CPROVER_GOTO_SYMEX_SYMEX_EVALUATION_ORDER_H

#include <util/expr.h>
#include <util/mp_arith.h>

#include <functional>
#include <optional>
#include <vector>

#define EVALUATION_ORDER_BEGIN "evaluation_order_begin"
#define EVALUATION_ORDER_NODE "evaluation_order_node"
#define EVALUATION_ORDER_END "evaluation_order_end"
#define EVALUATION_ORDER_ACCESS "evaluation_order_access"
#define EVALUATION_ORDER_PENDING "evaluation_order_pending"

class goto_symex_statet;
class namespacet;

/// \brief The footprint log of --evaluation-order-strict-symex, maintained
/// during symbolic execution.
class symex_evaluation_ordert
{
public:
  symex_evaluation_ordert(
    const std::function<void(goto_symex_statet &, const exprt &, const exprt &)>
      symex_assign,
    const namespacet &ns)
    : symex_assign(symex_assign), ns(ns)
  {
  }

  /// Returns true if \p function_identifier is one of the markers
  /// `__CPROVER_evaluation_order_{begin,node,end}`.
  static bool is_marker(const irep_idt &function_identifier);

  /// Symbolically executes a marker call. Markers describe the position in
  /// the program and not the path taken to it, so this is also done in
  /// states that are not reachable, which keeps the regions balanced.
  /// \param state The symex state
  /// \param function_identifier The marker, see \ref is_marker
  /// \param arguments The call arguments
  void symex_marker(
    goto_symex_statet &state,
    const irep_idt &function_identifier,
    const exprt::operandst &arguments);

  /// Symbolically executes a `__CPROVER_evaluation_order_access` call.
  /// \param state The symex state
  /// \param lhs The LHS of the call
  /// \param arguments The call arguments: the address of the accessed lvalue
  ///   without dereferences, the number of bytes, whether it is a write and
  ///   whether a pointer may point to the accessed object
  void symex_access(
    goto_symex_statet &state,
    const exprt &lhs,
    const exprt::operandst &arguments);

  /// Symbolically executes a `__CPROVER_evaluation_order_pending` call.
  /// \param state The symex state
  /// \param lhs The LHS of the call
  void symex_pending(goto_symex_statet &state, const exprt &lhs);

private:
  /// An object that an address may point to.
  struct targett
  {
    /// The L1 identifier of the object, or the pseudo-object of integer
    /// addresses.
    irep_idt object;
    /// The condition (renamed to L2) under which the address points to the
    /// object.
    exprt condition;
    /// The offset of the address in the object, renamed to L2.
    exprt offset;
    std::optional<mp_integer> constant_offset;
  };

  /// Determines the objects that \p address may point to, from the value set
  /// of \p state, as a dereference of \p address does.
  /// \param state The symex state
  /// \param address The address, without dereferences
  /// \param [out] unattributed The condition (renamed to L2) under which
  ///   \p address is neither null nor the address of one of the returned
  ///   objects (for instance, an invalid pointer); false if there is none
  /// \return The objects
  std::vector<targett> resolve(
    goto_symex_statet &state,
    const exprt &address,
    exprt &unattributed) const;

  const std::function<void(goto_symex_statet &, const exprt &, const exprt &)>
    symex_assign;
  const namespacet &ns;
};

#endif // CPROVER_GOTO_SYMEX_SYMEX_EVALUATION_ORDER_H
