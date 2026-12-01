/*******************************************************************\

Module: Inline assembly: the operand interface of GCC-style statements

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// The operands, clobbers and labels of a GCC-style inline assembly statement,
/// with their constraints interpreted.

#ifndef CPROVER_ASSEMBLER_ASM_OPERANDS_H
#define CPROVER_ASSEMBLER_ASM_OPERANDS_H

#include <util/expr.h>
#include <util/irep.h>

#include <optional>
#include <set>
#include <string>
#include <vector>

class code_asm_gcct;
class asm_semanticst;

/// One operand of an inline assembly statement
struct asm_operandt
{
  enum class kindt
  {
    /// held in a register: the model uses block-local storage
    REGISTER,
    /// the C lvalue itself, accessed in place
    MEMORY,
    /// a constant
    IMMEDIATE,
    /// an x86 or AArch64 flag output `=@cc<cond>`
    FLAG_OUTPUT
  };

  kindt kind = kindt::REGISTER;
  /// whether the constraint allows memory: for an operand of kind REGISTER,
  /// GCC may choose either, see \ref asm_operandst::memory_alternative
  bool may_be_memory = false;
  /// whether the constraint allows an immediate (for inputs only): for an
  /// operand of kind REGISTER, GCC may print the constant instead
  bool may_be_immediate = false;
  bool is_output = false;
  /// true for inputs and for `+` outputs
  bool is_read = false;
  /// for outputs: whether the constraint has the earlyclobber modifier `&`
  bool earlyclobber = false;
  /// the symbolic name used in `%[name]`, if any
  irep_idt name;
  std::string constraint;
  /// the C expression; an lvalue for outputs
  exprt expr;
  /// for constraints that name one register, the architecture's name of it
  std::string fixed_register;
  /// for FLAG_OUTPUT: the condition, e.g. "e" for `=@cce`
  std::string flag_condition;
  /// for inputs with a matching constraint: the output they initialise
  std::optional<std::size_t> tied_output;

  /// \return Whether \p expr designates an object (rather than a value)
  bool is_lvalue() const;
};

/// The operand interface of a GCC-style inline assembly statement, numbered as
/// GCC numbers them: outputs first, then inputs.
class asm_operandst
{
public:
  std::vector<asm_operandt> operands;
  std::size_t number_of_outputs = 0;
  /// the C labels of `asm goto`, as given in the statement
  std::vector<irep_idt> labels;
  /// the base names of the labels, for `%l[name]`
  std::vector<irep_idt> label_names;
  std::set<std::string> clobbers;
  /// true if the statement has no operand lists at all ("basic asm"), in
  /// which case `%` in the template is not special
  bool is_basic = false;

  bool clobbers_memory() const
  {
    return clobbers.count("memory") != 0;
  }

  /// \return the index of the operand named \p name, if any
  std::optional<std::size_t> find(const irep_idt &name) const;

  /// \return the index of the label with base name \p name, if any
  std::optional<std::size_t> find_label(const irep_idt &name) const;

  /// Choose the memory alternative for register operand \p index, whose
  /// constraint allows memory as well (see \ref asm_operandt::may_be_memory),
  /// and for the inputs tied to it.
  /// \param index: the operand
  /// \param [out] error: why GCC cannot choose memory, if it cannot
  /// \return true on success
  bool memory_alternative(std::size_t index, std::string &error);

  /// Interpret the operands of \p code.
  /// \param code: the statement
  /// \param semantics: for architecture-specific constraint letters; may be
  ///   nullptr, in which case only generic letters are understood
  /// \param [out] error: why the operands could not be interpreted
  /// \return true on success
  bool parse(
    const code_asm_gcct &code,
    const asm_semanticst *semantics,
    std::string &error);
};

#endif // CPROVER_ASSEMBLER_ASM_OPERANDS_H
