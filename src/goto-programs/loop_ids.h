/*******************************************************************\

Module: Loop IDs

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Loop IDs

#ifndef CPROVER_GOTO_PROGRAMS_LOOP_IDS_H
#define CPROVER_GOTO_PROGRAMS_LOOP_IDS_H

#include <util/ui_message.h>

#include "goto_program.h"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

class goto_functionst;
class goto_modelt;
class namespacet;

/// Loop id used to identify loops. It consists of two arguments:
/// `function_id`
///     the function id stored as keys of `function_mapt`; and
/// `loop_number`
///     the index of loop indicated by `loop_number` of backward
///     goto instruction.
struct loop_idt
{
  loop_idt(const irep_idt &function_id, const unsigned int loop_number)
    : function_id(function_id), loop_number(loop_number)
  {
  }

  loop_idt(const loop_idt &other) = default;

  irep_idt function_id;
  unsigned int loop_number;

  bool operator==(const loop_idt &o) const
  {
    return function_id == o.function_id && loop_number == o.loop_number;
  }

  bool operator!=(const loop_idt &o) const
  {
    return !operator==(o);
  }

  bool operator<(const loop_idt &o) const
  {
    return function_id < o.function_id ||
           (function_id == o.function_id && loop_number < o.loop_number);
  }
};

/// A pseudo-loop is a loop whose backwards goto can never be taken, such as
/// `do { ... } while(0)`, which C macros commonly expand to.
/// \param ns: Namespace used to simplify the condition of \p backwards_goto
/// \param backwards_goto: Backwards goto instruction closing the loop
/// \return True if and only if the condition of \p backwards_goto
///   simplifies to false
bool is_pseudo_loop(
  const namespacet &ns,
  const goto_programt::instructiont &backwards_goto);

/// The loops of \p goto_program that are not pseudo-loops, in program order.
/// The position of a loop in this sequence is its index in its real-loop ID
/// (see \ref real_loop_id). Unlike its loop number, this index does not
/// change when pseudo-loops are added before the loop.
/// \param ns: Namespace used to identify pseudo-loops
/// \param goto_program: Goto program whose location numbers are up to date
/// \return The backwards goto instructions closing the loops
std::vector<goto_programt::const_targett>
real_loops(const namespacet &ns, const goto_programt &goto_program);

/// The prefix of the part after the function name in a real-loop ID. It
/// cannot occur in a label or a loop number.
constexpr char real_loop_id_prefix[] = "L-";

/// \return The real-loop ID `F.L-N` of the loop with index \p index in
///   \ref real_loops of the function \p function_id
std::string real_loop_id(const irep_idt &function_id, std::size_t index);

/// \return The real-loop ID `F.L-N-S` of the loop with index \p index in
///   \ref real_loops of the function \p function_id, where S is its sketch
///   (see \ref loop_sketch) as 16 hexadecimal digits
std::string real_loop_id(
  const irep_idt &function_id,
  std::size_t index,
  std::uint64_t sketch);

/// The part after the function name of a real-loop ID.
struct real_loop_idt
{
  /// Index of the loop in \ref real_loops
  std::size_t index;
  /// Sketch of the loop, see \ref loop_sketch
  std::optional<std::uint64_t> sketch;
};

/// \return The parts of \p loop_nr_label if it has the form `L-N` or
///   `L-N-S` of the part after the function name in a real-loop ID, an empty
///   optional otherwise
std::optional<real_loop_idt>
parse_real_loop_id(const std::string &loop_nr_label);

/// Result of \ref resolve_real_loop_id.
struct real_loop_resolutiont
{
  /// The loop that the ID refers to, if any
  std::optional<goto_programt::const_targett> loop;
  /// If set, the reason why the user should update the ID, which includes
  /// the current ID of the loop
  std::optional<std::string> warning;
};

/// Find the loop that a real-loop ID refers to. Without a sketch, this is the
/// loop with the given index. With a sketch, it is the loop whose sketch is
/// most similar, provided that it is clearly more similar than all other
/// loops, and otherwise the loop with the given index. A warning is produced
/// unless both agree and the loop has not changed much.
/// \param ns: Namespace to identify pseudo-loops and compute sketches
/// \param function_id: Name of the function that \p goto_program belongs to
/// \param goto_program: Goto program whose location numbers are up to date
/// \param id: Real-loop ID without the function name
/// \return The loop, if any, and a warning, if any
real_loop_resolutiont resolve_real_loop_id(
  const namespacet &ns,
  const irep_idt &function_id,
  const goto_programt &goto_program,
  const real_loop_idt &id);

void show_loop_ids(
  ui_message_handlert::uit,
  const goto_modelt &);

void show_loop_ids(
  ui_message_handlert::uit,
  const namespacet &,
  const goto_functionst &);

void show_loop_ids(
  ui_message_handlert::uit,
  const namespacet &,
  const irep_idt &function_id,
  const goto_programt &);

#endif // CPROVER_GOTO_PROGRAMS_LOOP_IDS_H
