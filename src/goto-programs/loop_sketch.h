/*******************************************************************\

Module: Loop Sketches

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Sketches of loops that change little when a loop changes little

#ifndef CPROVER_GOTO_PROGRAMS_LOOP_SKETCH_H
#define CPROVER_GOTO_PROGRAMS_LOOP_SKETCH_H

#include "goto_program.h"

#include <cstdint>

class namespacet;

/// Compute a sketch of the instructions of the loop closed by
/// \p backwards_goto, which makes it possible to find a loop again after
/// other loops were added before it or after the loop itself was edited.
///
/// Each instruction from the loop head to \p backwards_goto is mapped to a
/// fingerprint, which does not include:
/// - the names of local variables (but those of functions and of variables
///   with static lifetime);
/// - types and the values of constants, so that the sketch does not depend
///   on configuration parameters such as array sizes;
/// - branch targets, source locations and other comments.
/// `ASSERT`, `ASSUME`, `SKIP` and `LOCATION` instructions and the backwards
/// gotos of pseudo-loops are ignored. The sketch is a b-bit MinHash
/// signature of the multiset of fingerprints: 16 components of 4 bits each.
/// The result is the same on all platforms.
/// \param ns: Namespace to look up symbols and identify pseudo-loops
/// \param goto_program: Goto program containing \p backwards_goto
/// \param backwards_goto: Backwards goto instruction closing the loop; the
///   location numbers of \p goto_program must be up to date
/// \return The sketch
std::uint64_t loop_sketch(
  const namespacet &ns,
  const goto_programt &goto_program,
  goto_programt::const_targett backwards_goto);

/// Estimate the similarity of the loops with sketches \p a and \p b: the
/// Jaccard index of their multisets of instruction fingerprints.
/// \return A value between 0 (different) and 1 (equal)
double loop_sketch_similarity(std::uint64_t a, std::uint64_t b);

#endif // CPROVER_GOTO_PROGRAMS_LOOP_SKETCH_H
