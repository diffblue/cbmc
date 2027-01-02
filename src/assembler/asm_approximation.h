/*******************************************************************\

Module: Conservative approximation of inline assembly

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// Conservative approximation of inline assembly statements whose
/// instructions are not modeled: everything the statement may change is
/// assigned a nondeterministic value.

#ifndef CPROVER_ASSEMBLER_ASM_APPROXIMATION_H
#define CPROVER_ASSEMBLER_ASM_APPROXIMATION_H

#include <util/expr.h>
#include <util/irep.h>
#include <util/std_expr.h>

#include <optional>
#include <vector>

class goto_programt;
class namespacet;
class source_locationt;
class symbol_table_baset;

/// The C-level footprint of an inline assembly statement: what the statement
/// may read and write.
struct asm_footprintt
{
  /// Expressions the statement may read. These are evaluated (and hence
  /// subject to the usual checks) before the statement.
  std::vector<exprt> reads;

  /// Lvalues the statement may write.
  std::vector<exprt> writes;

  /// Expressions whose values the statement may use as addresses: the objects
  /// they point to may be written. Arrays decay to the address of their first
  /// element, casts to integer types are looked through, and the pointer
  /// members of structs and unions are included.
  std::vector<exprt> addresses;

  /// Whether the statement may access memory not described by its operands
  /// (a "memory" clobber, basic assembly, or an MSVC-style block).
  bool arbitrary_memory = false;
};

/// Builds the instructions that conservatively approximate an inline assembly
/// statement given its footprint. The objects of static lifetime are
/// computed once and shared across statements.
class asm_approximationt
{
public:
  explicit asm_approximationt(symbol_table_baset &_symbol_table)
    : symbol_table(_symbol_table)
  {
  }

  /// Appends to \p dest instructions that
  /// 1. evaluate the reads of \p footprint;
  /// 2. record the addresses of the writes and the values of the addresses
  ///    of \p footprint in temporaries;
  /// 3. assign nondeterministic values to the objects the addresses point to;
  /// 4. if \p footprint has arbitrary memory accesses: assign
  ///    nondeterministic values to the objects of static lifetime, to the
  ///    objects that pointers stored in objects of static lifetime point to,
  ///    and to \p address_taken_locals;
  /// 5. assign nondeterministic values to the writes, at the addresses they
  ///    had before the statement and, for writes whose address depends on the
  ///    program state, also at the addresses they have after it, as compilers
  ///    differ in when they compute these addresses;
  /// 6. assign a nondeterministic rounding mode.
  /// Objects that are reachable only through other pointers (for example, a
  /// caller's local variables or heap objects not referenced by an object of
  /// static lifetime) are not changed.
  /// \param footprint: What the statement may read and write
  /// \param address_taken_locals: The local variables of the enclosing
  ///   function whose address is taken
  /// \param function_id: Name of the enclosing function, which temporaries
  ///   are added to
  /// \param source_location: Location of the statement
  /// \param dest: Goto program to append the instructions to
  void operator()(
    const asm_footprintt &footprint,
    const std::vector<symbol_exprt> &address_taken_locals,
    const irep_idt &function_id,
    const source_locationt &source_location,
    goto_programt &dest);

  /// An output operand that a statement whose instructions are all modeled
  /// writes, but none of these instructions does: the lvalue and the value it
  /// receives, or no value if the value is not known.
  struct outputt
  {
    exprt lvalue;
    std::optional<exprt> value;
  };

  /// Appends to \p dest instructions that
  /// 1. record the values of \p outputs and the addresses of their lvalues
  ///    in temporaries, unless these do not depend on the program state;
  /// 2. execute \p instructions, the translation of the instructions of the
  ///    statement, which are moved to \p dest;
  /// 3. assign the lvalues of \p outputs their values, or nondeterministic
  ///    values if no value is given.
  /// \param outputs: The outputs to assign
  /// \param instructions: The translation of the instructions
  /// \param function_id: Name of the enclosing function, which temporaries
  ///   are added to
  /// \param source_location: Location of the statement
  /// \param dest: Goto program to append the instructions to
  void assign_outputs(
    const std::vector<outputt> &outputs,
    goto_programt &instructions,
    const irep_idt &function_id,
    const source_locationt &source_location,
    goto_programt &dest);

  /// \return The local variables of \p body whose address is taken, sorted by
  ///   name and excluding objects of static lifetime and constant objects.
  static std::vector<symbol_exprt>
  address_taken_locals(const goto_programt &body, const namespacet &ns);

  /// \return True iff the address of the lvalue \p lvalue (of the object
  ///   that contains it, for a bit field) depends on the program state, as
  ///   for `a[i]` or `*p`. Compilers differ in whether they compute the
  ///   address of such an output operand before or after the statement has
  ///   written its other outputs.
  static bool has_state_dependent_address(const exprt &lvalue);

  /// Appends to \p dest the expressions contained in \p expr that may hold
  /// addresses, as described for \ref asm_footprintt::addresses.
  static void collect_addresses(
    const exprt &expr,
    const namespacet &ns,
    std::vector<exprt> &dest);

private:
  symbol_table_baset &symbol_table;

  /// The modifiable objects of static lifetime, sorted by name; computed on
  /// first use.
  std::optional<std::vector<symbol_exprt>> static_objects;

  const std::vector<symbol_exprt> &get_static_objects();

  /// Appends to \p dest the declaration of a fresh temporary of the function
  /// \p function_id, whose name starts with \p base_name, and the assignment
  /// of \p value to it, and adds the temporary to \p temporaries.
  /// \return The temporary
  symbol_exprt snapshot(
    const exprt &value,
    const std::string &base_name,
    const irep_idt &function_id,
    const source_locationt &source_location,
    std::vector<symbol_exprt> &temporaries,
    goto_programt &dest);

  /// \return \p lvalue, but at the address it has now: if the address of
  ///   \p lvalue depends on the program state, the address is recorded in a
  ///   temporary as described for \ref snapshot. For a bit field, whose
  ///   address cannot be taken, the address of the enclosing object is
  ///   recorded.
  exprt at_current_address(
    const exprt &lvalue,
    const irep_idt &function_id,
    const source_locationt &source_location,
    std::vector<symbol_exprt> &temporaries,
    goto_programt &dest);
};

#endif // CPROVER_ASSEMBLER_ASM_APPROXIMATION_H
