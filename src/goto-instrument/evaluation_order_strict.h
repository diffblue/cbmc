/*******************************************************************\

Module: Footprint check for --evaluation-order-strict

Author: Iason Marmanis

\*******************************************************************/

/// \file
/// Footprint check for --evaluation-order-strict
///
/// With --evaluation-order-strict, goto conversion executes the evaluations
/// of each full expression in one order that the C standard permits, and
/// marks which evaluation each part of the code belongs to (see
/// goto_convert_evaluation_order.cpp). This pass then checks, along each
/// path, that no two evaluations whose order the standard leaves open
/// conflict:
/// - neither writes memory that the other one reads or writes, counting
///   all accesses, also those in called functions and writes that are later
///   undone, and
/// - the execution does not end (exit, abort, an assumption that does not
///   hold) during an evaluation that is unordered with others, unless
///   those only read variables that are not volatile.
///
/// If these checks hold on a path, then, within the limitations below,
/// every order that the standard permits executes the same steps with the
/// same values: swapping two adjacent evaluations that do not conflict
/// leaves the values they read, and hence their accesses, unchanged. So
/// the one order that is executed covers all orders, including the
/// undefined behaviour of C11 6.5p2 and any property whose outcome depends
/// on the order. The check is deliberately stricter
/// than the standard: it reports every conflict between unordered
/// evaluations, also between function calls, whose order is merely
/// unspecified, and also when the conflicting accesses do not change the
/// result (as two writes of the same value).
///
/// Accesses are compared byte by byte, so that distinct elements and members
/// of one object do not conflict (C11 3.14). Accesses to bit-fields and to
/// objects whose size is not known (deallocation, array_set and similar
/// built-ins) are accesses to all bytes of the object. Return values and
/// temporaries introduced by goto conversion are not tracked, as they are
/// passed on in the order of evaluation; deallocating an object counts as a
/// write to it, and reading a volatile object counts as a write. A local
/// variable whose address is never taken is only tracked within the
/// expressions of its own function, as no other evaluation can access it.
///
/// The pass determines where memory is accessed in the same way for both
/// ways of tracking the footprints of the evaluations
/// (evaluation_order_trackingt), which differ in where the footprints are
/// kept.
///
/// **Witness byte** (the default): the footprints are kept in ghost state of
/// the program. Before the program starts, one byte (an object number and an
/// offset) is chosen nondeterministically, and the ghost state records which
/// evaluations of the current expression have read and written this byte,
/// as two bit masks. Each access checks, if it accesses the witness byte,
/// that the byte was not accessed in a conflicting way by an evaluation
/// unordered with it. As any byte may be the witness, a conflict on any byte
/// fails the check for some choice of the witness; this is how CBMC tracks
/// deallocated and dead objects as well. An access at the null address
/// accesses no memory, as with footprints in symex (below); a member at a
/// nonzero offset of a null pointer is at an integer address (but not a
/// bit-field, whose access is one to the whole object). Scalar
/// variables whose address is never taken are tracked in ghost variables of
/// their own, which symex can mostly evaluate as constants.
///
/// A call within an evaluation may evaluate an expression with unordered
/// evaluations of its own, which opens a nested level; recursion nests one
/// level per call. The ghost state of the innermost open level is kept in
/// global variables, and each expression saves the state of the enclosing
/// level in local variables of its function when it begins and restores it
/// when it ends, so symex keeps one saved copy per open expression and the
/// depth of nesting is not limited. An access is checked against the
/// innermost level only: whether it conflicts at an enclosing level is
/// fixed when the innermost expression begins, as the evaluations of the
/// enclosing levels do not change while it is open, and when it ends, its
/// accesses are recorded as accesses of the enclosing evaluation that
/// contains it. The variables with static lifetime that an expression saves
/// are those in its static footprint (see below).
///
/// **Footprints in symex** (--evaluation-order-strict-symex): the footprints
/// are not kept in the program. The markers remain, and the pass inserts,
/// before each access that may execute within a marked evaluation (also in
/// the functions called from one),
///
///     result = __CPROVER_evaluation_order_access(
///       lvalue, size, is_write, may_be_pointed_to);
///     ASSERT result
///
/// and, before each assumption that may end the execution,
///
///     result = __CPROVER_evaluation_order_pending();
///     ASSERT condition || !result
///
/// Symex interprets these calls and the markers (see
/// goto-symex/symex_evaluation_order.h): it logs the accesses of the
/// evaluations of each expression that is being evaluated, by the object
/// that it resolves the lvalue to, as for the access itself, and answers
/// whether the access conflicts with a logged access of an evaluation that
/// is unordered with the current one. Each access tells symex whether a
/// pointer may point to the accessed object (\c may_be_pointed_to): false
/// for a variable whose address the program never takes. Symex treats
/// integer addresses as offsets in one pseudo-object, as CBMC's pointer
/// encoding does, and an access through a null pointer as an access to no
/// memory. An access through a pointer that symex cannot attribute to an
/// object (an invalid pointer) is, for these values of the pointer, an
/// access to unknown memory: it conflicts with the accesses to any object
/// that a pointer may point to by the evaluations unordered with it, and is
/// not reported if there are none (the pointer check reports invalid
/// dereferences).
///
/// Before instrumenting, the pass computes a static footprint of each
/// evaluation: the variables that it and the functions it calls may read
/// and write directly, and whether they read or write through pointers. An
/// access through a pointer counts as an access to any memory, as the value
/// sets of the pointer analyses can miss targets. An evaluation whose
/// static footprint conflicts with no evaluation unordered with it, and
/// that contains no assumption that may end the execution, is not tracked;
/// if this holds for all evaluations of an expression, the markers of the
/// expression are removed.
///
/// Limitations of this prototype:
/// - The state of the CPROVER library (`__CPROVER_` prefix) is not tracked,
///   so conflicts through it are missed: the rounding mode (fesetround in
///   one evaluation, floating-point arithmetic in another) and the
///   bookkeeping of malloc (the order of two allocations is observable by
///   comparing their addresses).
/// - Of the assumptions in the models of the built-in library, only those
///   that always end the execution (exit, abort) are checked. The models use
///   assumptions to constrain their nondeterministic results (rand, the math
///   functions, input), which is only sound if each of them can be
///   satisfied from every state.
/// - With footprints in symex, the check needs symex: other consumers of the
///   goto program see calls of functions without a body. Transformations
///   that run after this pass must keep these calls (the slicers do).
/// - Programs with several threads are not supported: the ghost state of the
///   witness byte is shared by all threads, and symex keeps one stack of
///   open expressions.
/// - The checks are properties, not constraints: both back ends choose a
///   byte nondeterministically (the witness byte; in symex, a witness offset
///   per object for accesses at symbolic offsets), so a check that holds as
///   an assumption does not exclude a conflict. With --cover, which turns
///   assertions into assumptions, a conflict thus does not cut the path, as
///   for the dead-object check and __CPROVER_dead_object.
/// - Paths that symex cuts itself are not checked: unwinding assumptions
///   (use --unwinding-assertions), and loops with an empty body, which symex
///   turns into assumptions (use --no-self-loops-to-assumptions).
/// - Input and output (e.g., printf) are not tracked.
/// - Expressions with more than 64 evaluations, and expressions with a
///   statement expression that may jump out of them, fail a property
///   instead of being checked.
/// - Two reads of volatile objects within one operand that has no other
///   side effects (v + v) are one evaluation, so they are not checked
///   against each other.
/// - In C++ files, main and the functions with extern "C" linkage have
///   the mode of C, so their expressions are checked with the rules of C,
///   also where C++ fixes the order (braced initializer lists).

#ifndef CPROVER_GOTO_INSTRUMENT_EVALUATION_ORDER_STRICT_H
#define CPROVER_GOTO_INSTRUMENT_EVALUATION_ORDER_STRICT_H

class goto_modelt;
class message_handlert;

/// Where --evaluation-order-strict keeps the footprints of the evaluations,
/// see the file description.
enum class evaluation_order_trackingt
{
  /// In ghost state of the program, which records the accesses to one byte
  /// that is chosen nondeterministically.
  WITNESS,
  /// In symex, which interprets the markers and the queries that the pass
  /// inserts.
  SYMEX
};

/// Instrument all accesses and assumptions that may execute within an
/// evaluation that goto conversion has marked for --evaluation-order-strict,
/// tracking the footprints as \p tracking says, see the file description.
/// With evaluation_order_trackingt::WITNESS the markers are replaced by
/// ghost code; with evaluation_order_trackingt::SYMEX they remain for symex.
/// Call this once the program is complete (all functions linked, function
/// pointers removed). Does nothing if \p goto_model contains no markers.
void instrument_evaluation_order_strict(
  goto_modelt &goto_model,
  evaluation_order_trackingt tracking,
  message_handlert &);

#endif // CPROVER_GOTO_INSTRUMENT_EVALUATION_ORDER_STRICT_H
