/*******************************************************************\

Module: Symex footprint log for --evaluation-order-strict-symex

Author: Iason Marmanis

\*******************************************************************/

/// \file
/// Symex footprint log for --evaluation-order-strict-symex, state

#ifndef CPROVER_GOTO_SYMEX_SYMEX_EVALUATION_ORDER_STATE_H
#define CPROVER_GOTO_SYMEX_SYMEX_EVALUATION_ORDER_STATE_H

#include <util/expr.h>
#include <util/mp_arith.h>

#include <analyses/guard.h>

#include <cstdint>
#include <map>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

/// \brief The state that symex maintains for --evaluation-order-strict-symex:
/// the full expressions with unordered evaluations that are being evaluated,
/// and the memory that their evaluations have accessed so far.
///
/// This is a member of goto_symex_statet and not of goto_statet: like the
/// reads and writes of an atomic section, the accesses are recorded with the
/// guard under which they happen, so nothing is merged where paths join.
class symex_evaluation_order_statet
{
public:
  /// An access to a range of bytes of an object.
  struct eventt
  {
    /// The offset of the first byte in the object, renamed to L2. Nil for an
    /// access to the whole object.
    exprt offset;
    /// The value of \ref offset, if it is a constant.
    std::optional<mp_integer> constant_offset;
    /// The number of bytes; zero for an access to the whole object.
    mp_integer size;
    /// The guard of the state in which the access happens.
    guardt guard;
    /// The condition (renamed to L2) under which the access is to this
    /// object, where the accessed object depends on the value of a pointer.
    exprt condition;
    /// The condition (renamed to L2) under which the access conflicts with
    /// an earlier access of an evaluation unordered with its own, given
    /// \ref guard and \ref condition.
    exprt conflict;
  };

  /// The accesses of one kind that one evaluation performs to one object.
  struct evaluation_eventst
  {
    /// The evaluation, as the bit that the node marker gives.
    std::uint64_t evaluation;
    bool is_write;
    /// The accesses at constant offsets, by offset, and the largest number
    /// of bytes that one of them accesses.
    std::multimap<mp_integer, eventt> at_constant_offset;
    mp_integer largest_size;
    /// The accesses to the whole object.
    std::vector<eventt> others;
    /// The accesses of a known number of bytes at offsets that are not
    /// constant. They are only used to recognise repeated accesses; later
    /// accesses are compared with \ref at_symbolic_offset_footprint instead.
    std::vector<eventt> at_symbolic_offset;
    /// The condition (an L2 symbol, or nil if there is no such access) that
    /// one of the accesses of \ref at_symbolic_offset, under its guard and
    /// condition, accesses the byte at the offset of the witness of the
    /// object in the region (see regiont::witness).
    exprt at_symbolic_offset_footprint;
  };

  /// A full expression with unordered evaluations that is being evaluated,
  /// from its begin marker to its end marker.
  struct regiont
  {
    /// The evaluations that reads and writes are attributed to at this
    /// point, as given by the last node marker (zero: none).
    std::uint64_t read_evaluation = 0;
    std::uint64_t write_evaluation = 0;
    /// The evaluations that the current reads and writes, respectively, are
    /// not in conflict with.
    std::uint64_t read_ordered = 0;
    std::uint64_t write_ordered = 0;
    /// The evaluations that the current one is unordered with.
    std::uint64_t unordered = 0;
    /// The accesses so far, by the L1 identifier of the accessed object.
    /// Accesses through integer addresses are logged under a pseudo-object
    /// "integer addresses", at the integer as offset. Accesses that cannot
    /// be attributed to an object (through an invalid or unknown pointer)
    /// are logged as accesses to the whole of a pseudo-object "unknown
    /// memory", which may be any object that a pointer may point to.
    std::unordered_map<irep_idt, std::vector<evaluation_eventst>> log;
    /// The objects of \ref log that a pointer may point to: all but the
    /// variables whose address the program never takes, which unknown
    /// memory cannot be.
    std::unordered_set<irep_idt> pointed_to;
    /// For each object of \ref log that is accessed at an offset that is not
    /// constant: a nondeterministic offset (an L2 symbol), the *witness*.
    /// Two accesses of known sizes conflict iff they have a byte in common,
    /// that is, iff there is a value of the witness that both access; so an
    /// access is compared with the accesses at offsets that are not constant
    /// by asking whether it and one of them access the byte at the witness,
    /// which the solver may choose freely. This is linear in the number of
    /// accesses, where comparing the byte ranges pairwise is quadratic.
    std::unordered_map<irep_idt, exprt> witness;
  };

  /// The open regions, innermost last. An expression that a called function
  /// evaluates within an evaluation is a region of its own.
  std::vector<regiont> regions;

  /// The variables (nil until they are needed) whose L2 instances are the
  /// witnesses (regiont::witness) and the footprints at offsets that are not
  /// constant (evaluation_eventst::at_symbolic_offset_footprint). Each value
  /// is a new L2 instance, which the log refers to; so one variable of each
  /// kind is enough, as for the guards of goto_symext::symex_goto.
  exprt witness_variable{ID_nil};
  exprt footprint_variable{ID_nil};
};

#endif // CPROVER_GOTO_SYMEX_SYMEX_EVALUATION_ORDER_STATE_H
