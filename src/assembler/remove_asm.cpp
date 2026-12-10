/*******************************************************************\

Module: Remove 'asm' statements by compiling them into suitable
        standard goto program instructions

Author: Daniel Kroening

Date:   December 2014

\*******************************************************************/

/// \file
/// Remove 'asm' statements by compiling them into suitable standard goto
/// program instructions

#include "remove_asm.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/fresh_symbol.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/prefix.h>
#include <util/range.h>
#include <util/std_code.h>
#include <util/string_constant.h>
#include <util/suffix.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/remove_skip.h>

#include "asm_approximation.h"
#include "asm_semantics.h"
#include "assembler_parser.h"

#include <algorithm>
#include <cctype>
#include <functional>
#include <optional>
#include <set>

class remove_asmt
{
public:
  remove_asmt(
    symbol_tablet &_symbol_table,
    goto_functionst &_goto_functions,
    message_handlert &message_handler)
    : symbol_table(_symbol_table),
      goto_functions(_goto_functions),
      message_handler(message_handler),
      log(message_handler),
      approximate(_symbol_table),
      semantics(make_asm_semantics(config.ansi_c.arch))
  {
  }

  void operator()()
  {
    for(auto &f : goto_functions.function_map)
      process_function(f.first, f.second);
  }

protected:
  symbol_tablet &symbol_table;
  goto_functionst &goto_functions;
  message_handlert &message_handler;
  messaget log;
  asm_approximationt approximate;
  /// The instruction semantics of the architecture, if there are any
  std::unique_ptr<asm_semanticst> semantics;

  using instructionst = std::list<assembler_parsert::instructiont>;

  using handle_commandt = std::function<bool(
    const irep_idt &command,
    std::size_t pos,
    const assembler_parsert::instructiont &instruction,
    goto_programt &tmp_dest)>;

  void process_function(const irep_idt &, goto_functionst::goto_functiont &);

  void process_instruction(
    const irep_idt &function_id,
    goto_programt::instructiont &instruction,
    goto_programt &dest);

  void process_instruction_gcc(
    const irep_idt &function_id,
    const code_asm_gcct &,
    goto_programt &dest);

  void process_instruction_msc(
    const irep_idt &function_id,
    const code_asmt &,
    goto_programt &dest);

  instructionst parse(const irep_idt &assembly, const irep_idt &flavor);

  bool lower_gcc(
    const irep_idt &function_id,
    const code_asm_gcct &code,
    goto_programt &dest,
    std::string &failure);

  bool lower_alternative(
    const irep_idt &function_id,
    const code_asm_gcct &code,
    asm_operandst &operands,
    const std::vector<asm_instructiont> &instructions,
    goto_programt &dest,
    std::string &failure);

  bool lower_instructions(
    const std::vector<asm_instructiont> &instructions,
    asm_lowering_contextt &ctx,
    std::string &failure);

  std::optional<irep_idt> process_asm(
    const instructionst &instructions,
    goto_programt &dest,
    const handle_commandt &handle_command);

  void approximate_asm(
    const irep_idt &function_id,
    const code_asmt &code,
    const std::string &reason,
    const asm_footprintt &footprint,
    const std::string &writes_description,
    const std::string &addresses_description,
    goto_programt &dest);

  bool handle_gcc_command(
    const irep_idt &command,
    std::size_t pos,
    const assembler_parsert::instructiont &instruction,
    const code_asm_gcct &code,
    std::set<std::size_t> &written_operands,
    goto_programt &tmp_dest);

  bool handle_msc_command(
    const irep_idt &command,
    std::size_t pos,
    const assembler_parsert::instructiont &instruction,
    const irep_idt &function_id,
    const code_asmt &code,
    goto_programt &tmp_dest);

  void asm_function_call(
    const irep_idt &function_base_name,
    const exprt::operandst &operands,
    const source_locationt &source_location,
    goto_programt &dest);
};

/// Adds a call to a library function that implements an inline assembly
/// instruction. The function is declared if it does not exist yet; the
/// library provides its body.
///
/// \param function_base_name: Name of the function to call
/// \param operands: Arguments to be passed to the function, each of which is
///   converted to `void *`
/// \param source_location: Location of the inline assembly statement
/// \param dest: Goto program to append the function call to
void remove_asmt::asm_function_call(
  const irep_idt &function_base_name,
  const exprt::operandst &operands,
  const source_locationt &source_location,
  goto_programt &dest)
{
  const irep_idt &function_identifier = function_base_name;

  code_function_callt::argumentst arguments;

  const typet void_pointer = pointer_type(empty_typet{});

  for(const auto &op : operands)
    arguments.push_back(typecast_exprt::conditional_cast(op, void_pointer));

  code_typet fkt_type{
    code_typet::parameterst{
      arguments.size(), code_typet::parametert{void_pointer}},
    empty_typet{}};

  auto fkt = symbol_exprt{function_identifier, fkt_type}.with_source_location(
    source_location);

  dest.add(goto_programt::make_function_call(
    code_function_callt{std::move(fkt), std::move(arguments)},
    source_location));

  // do we have it?
  if(!symbol_table.has_symbol(function_identifier))
  {
    symbolt symbol{function_identifier, fkt_type, ID_C};
    symbol.base_name = function_base_name;

    symbol_table.add(symbol);

    goto_functions.function_map.emplace(function_identifier, goto_functiont());
  }
  else
  {
    DATA_INVARIANT_WITH_DIAGNOSTICS(
      symbol_table.lookup_ref(function_identifier).type == fkt_type,
      "types of function " + id2string(function_identifier) + " should match",
      symbol_table.lookup_ref(function_identifier).type.pretty(),
      fkt_type.pretty());
  }
}

/// Translates the given inline assembly code (which must be in either gcc or
/// msc style) to non-assembly goto program instructions
///
/// \param function_id: Name of function being processed
/// \param instruction: The goto program instruction containing the inline
///   assembly statements
/// \param dest: The goto program to append the new instructions to
void remove_asmt::process_instruction(
  const irep_idt &function_id,
  goto_programt::instructiont &instruction,
  goto_programt &dest)
{
  const code_asmt &code = to_code_asm(instruction.get_other());

  const irep_idt &flavor = code.get_flavor();

  if(flavor == ID_gcc)
    process_instruction_gcc(function_id, to_code_asm_gcc(code), dest);
  else if(flavor == ID_msc)
    process_instruction_msc(function_id, code, dest);
  else
    DATA_INVARIANT(false, "unexpected assembler flavor");
}

/// Builds a `fence` codet with the requested orderings.
/// \param source_location: Location of the fence
/// \param ww: Whether writes are ordered before later writes
/// \param rr: Whether reads are ordered before later reads
/// \param rw: Whether reads are ordered before later writes
/// \param wr: Whether writes are ordered before later reads
/// \param cumulative: Whether each of the requested orderings is cumulative,
///   i.e., also applies to the accesses of other threads that were observed
///   before the fence
static codet make_fence(
  const source_locationt &source_location,
  bool ww,
  bool rr,
  bool rw,
  bool wr,
  bool cumulative)
{
  codet code_fence{ID_fence};
  code_fence.add_source_location() = source_location;
  if(ww)
    code_fence.set(ID_WWfence, true);
  if(rr)
    code_fence.set(ID_RRfence, true);
  if(rw)
    code_fence.set(ID_RWfence, true);
  if(wr)
    code_fence.set(ID_WRfence, true);
  if(cumulative)
  {
    if(ww)
      code_fence.set(ID_WWcumul, true);
    if(rw)
      code_fence.set(ID_RWcumul, true);
    if(rr)
      code_fence.set(ID_RRcumul, true);
    if(wr)
      code_fence.set(ID_WRcumul, true);
  }
  return code_fence;
}

/// Parses the text of an inline assembly statement.
/// \param assembly: The assembly text
/// \param flavor: The flavor of the statement (gcc or msc)
/// \return The instructions, each a sequence of tokens
remove_asmt::instructionst
remove_asmt::parse(const irep_idt &assembly, const irep_idt &flavor)
{
  std::istringstream str(id2string(assembly));
  assembler_parsert assembler_parser{message_handler};
  assembler_parser.in = &str;
  // `#` starts a comment anywhere on x86 (which MSVC-style blocks are for),
  // Power, MIPS, RISC-V, s390, and LoongArch; on ARM and AArch64, it does so
  // only at the start of a line or statement and otherwise introduces an
  // immediate. For other targets, the latter is assumed, as it may only make
  // a statement be approximated rather than lose instructions.
  const std::string arch = id2string(config.ansi_c.arch);
  assembler_parser.hash_comment_anywhere =
    flavor == ID_msc || arch == "i386" || arch == "x86_64" || arch == "x32" ||
    arch == "powerpc" || arch == "ppc64" || arch == "ppc64le" ||
    has_prefix(arch, "mips") || arch == "riscv64" || arch == "s390" ||
    arch == "s390x" || arch == "loongarch64";
  // In MSVC-style blocks, `;` starts a comment, as in MASM.
  assembler_parser.semicolon_comment = flavor == ID_msc;
  assembler_parser.parse();
  return std::move(assembler_parser.instructions);
}

/// Shared scaffolding for translating gcc-style and msc-style inline assembly.
/// Delegates the translation of each instruction in \p instructions to
/// \p handle_command. The translation is appended to \p dest only if all
/// instructions are recognized by \p handle_command. A `lock` prefix is the
/// command of its instruction, and is not recognized: none of the
/// instructions that take it is modeled.
///
/// \param instructions: The parsed assembly text
/// \param dest: The goto program to append the new instructions to
/// \param handle_command: Translates a single command into \p tmp_dest and
///   returns whether the command was recognized
/// \return The first command that is not recognized, if any; nothing is
///   appended to \p dest in this case.
std::optional<irep_idt> remove_asmt::process_asm(
  const instructionst &instructions,
  goto_programt &dest,
  const handle_commandt &handle_command)
{
  goto_programt tmp_dest;

  for(const auto &instruction : instructions)
  {
    if(instruction.empty())
      continue;

    irep_idt command;
    std::size_t pos = 0;
    if(instruction.front().id() == ID_symbol)
    {
      command = instruction.front().get(ID_identifier);
      pos++;
    }

    if(!handle_command(command, pos, instruction, tmp_dest))
      return command;
  }

  dest.destructive_append(tmp_dest);
  return {};
}

/// Appends the conservative approximation of the inline assembly statement
/// \p code (see \ref asm_approximationt) to \p dest and warns about it.
///
/// \param function_id: Name of function being processed
/// \param code: The inline assembly code statement
/// \param reason: Why \p code is approximated, for the warning
/// \param footprint: What \p code may read and write
/// \param writes_description: Description of the writes in \p footprint,
///   for the warning
/// \param addresses_description: Description of the objects the addresses
///   in \p footprint point to, for the warning
/// \param dest: The goto program to append the new instructions to
void remove_asmt::approximate_asm(
  const irep_idt &function_id,
  const code_asmt &code,
  const std::string &reason,
  const asm_footprintt &footprint,
  const std::string &writes_description,
  const std::string &addresses_description,
  goto_programt &dest)
{
  approximate(footprint, function_id, code.source_location(), dest);

  std::vector<std::string> parts;
  if(!footprint.writes.empty())
    parts.push_back(writes_description);
  if(!footprint.addresses.empty())
    parts.push_back(addresses_description);
  if(footprint.goto_target.has_value())
    parts.push_back("the choice of the label it jumps to (if any)");
  if(footprint.arbitrary_memory)
  {
    parts.push_back("all objects of static lifetime");
    parts.push_back(
      "the address-taken local variables of the functions on the call stack");
    parts.push_back("the objects reachable from any of these");
  }
  parts.push_back("the rounding mode");

  std::string havocked;
  for(std::size_t i = 0; i < parts.size(); ++i)
  {
    if(i > 0)
      havocked += i + 1 == parts.size() ? (i > 1 ? ", and " : " and ") : ", ";
    havocked += parts[i];
  }

  log.warning() << "approximating inline assembly statement at "
                << code.source_location() << ": " << reason << ", so "
                << havocked
                << (parts.size() == 1 ? " is assigned a nondeterministic value"
                                      : " are assigned nondeterministic values")
                << "; other objects are assumed to be unchanged"
                << (footprint.addresses.empty() && !footprint.arbitrary_memory
                      ? ""
                      : ", and the pointers stored in the changed objects are "
                        "assumed to be null, previous values of such "
                        "pointers, or pointers into the reachable objects at "
                        "offsets that are multiples of the alignment of their "
                        "target type and at which an object of that type "
                        "fits")
                << messaget::eom;
}

/// \return The constraint of the operand \p operand of a gcc-style statement,
///   or the empty string if it has none.
static std::string gcc_constraint(const exprt &operand)
{
  if(operand.operands().size() != 2)
    return {};
  const exprt &constraint = to_binary_expr(operand).op0();
  if(constraint.id() != ID_string_constant)
    return {};
  return id2string(to_string_constant(constraint).value());
}

/// \return The index of the output among \p outputs that an input with
///   constraint \p constraint is tied to by a matching constraint (a number,
///   or the symbolic name of the output in brackets), if any.
static std::optional<std::size_t>
matched_output(const std::string &constraint, const exprt::operandst &outputs)
{
  if(
    !constraint.empty() && constraint.size() <= 2 &&
    std::all_of(
      constraint.begin(),
      constraint.end(),
      [](char c) { return isdigit(static_cast<unsigned char>(c)) != 0; }))
  {
    const std::size_t index = std::stoul(constraint);
    if(index < outputs.size())
      return index;
    return {};
  }

  if(
    constraint.size() > 2 && constraint.front() == '[' &&
    constraint.back() == ']')
  {
    const std::string name = constraint.substr(1, constraint.size() - 2);
    for(std::size_t i = 0; i < outputs.size(); ++i)
    {
      if(id2string(outputs[i].get(ID_identifier)) == name)
        return i;
    }
  }

  return {};
}

/// \return Whether converting a value of type \p from to type \p to keeps
///   its bits, so that the converted value is what a register that holds the
///   value as an input of type \p from holds as an output of type \p to.
static bool
same_register_value(const typet &from, const typet &to, const namespacet &ns)
{
  if(from == to)
    return true;

  auto is_bit_vector = [](const typet &type)
  {
    return type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
           type.id() == ID_pointer || type.id() == ID_c_enum_tag;
  };
  if(!is_bit_vector(from) || !is_bit_vector(to))
    return false;

  const auto from_width = pointer_offset_bits(from, ns);
  return from_width.has_value() && from_width == pointer_offset_bits(to, ns);
}

/// \return The output operands of \p code, a statement whose instructions
///   are all modeled, that the translation of the instructions does not
///   write, but the statement does: those with an `=` constraint whose
///   indices are not in \p written_operands. An output that is tied to an
///   input by a matching constraint receives the value of that input, as the
///   instructions do not change the register that holds both, provided that
///   the value of the input can be converted to the type of the output
///   without changing its bits. The other outputs receive nondeterministic
///   values. In-out operands (`+`) keep their values.
static std::vector<asm_approximationt::outputt> outputs_of_modeled(
  const code_asm_gcct &code,
  const std::set<std::size_t> &written_operands,
  const namespacet &ns)
{
  const exprt::operandst &outputs = code.outputs().operands();

  std::vector<std::optional<asm_approximationt::outputt>> assigned{
    outputs.size()};
  for(std::size_t i = 0; i < outputs.size(); ++i)
  {
    if(
      outputs[i].operands().size() == 2 &&
      gcc_constraint(outputs[i]).find('+') == std::string::npos &&
      written_operands.find(i) == written_operands.end())
    {
      assigned[i] =
        asm_approximationt::outputt{to_binary_expr(outputs[i]).op1(), {}};
    }
  }

  // inputs tied to the outputs; an output tied to more than one input is
  // assigned a nondeterministic value
  std::vector<std::size_t> ties(outputs.size(), 0);
  for(const auto &input : code.inputs().operands())
  {
    const auto index = matched_output(gcc_constraint(input), outputs);
    if(!index.has_value() || !assigned[*index].has_value())
      continue;

    auto &output = *assigned[*index];
    const exprt &value = to_binary_expr(input).op1();
    if(
      ++ties[*index] == 1 &&
      same_register_value(value.type(), output.lvalue.type(), ns))
    {
      output.value = value;
    }
    else
      output.value.reset();
  }

  std::vector<asm_approximationt::outputt> result;
  for(auto &output : assigned)
  {
    if(output.has_value())
      result.push_back(std::move(*output));
  }
  return result;
}

/// \return The reason for approximating a statement whose instruction
///   \p unknown_command (if not empty) is not modeled, for the warning.
static std::string not_modeled(const irep_idt &unknown_command)
{
  if(unknown_command.empty())
    return "an instruction is not modeled";
  return "instruction '" + id2string(unknown_command) + "' is not modeled";
}

/// \return Whether \p code has more than one output operand, one of which has
///   an address that depends on the program state (see
///   \ref asm_approximationt::has_state_dependent_address). As compilers
///   differ in whether they compute that address before or after the
///   statement writes its other outputs, assigning the outputs as described
///   for \ref outputs_of_modeled would exclude behaviours.
static bool output_addresses_may_change(const code_asm_gcct &code)
{
  const exprt::operandst &outputs = code.outputs().operands();
  if(outputs.size() < 2)
    return false;

  for(const auto &output : outputs)
  {
    if(
      output.operands().size() == 2 &&
      asm_approximationt::has_state_dependent_address(
        to_binary_expr(output).op1()))
    {
      return true;
    }
  }

  return false;
}

/// Translates the gcc-style statement \p code using the instruction semantics
/// of the architecture.
///
/// \param function_id: Name of function being processed
/// \param code: The inline assembly code statement to translate
/// \param dest: The goto program to append the translation to
/// \param [out] failure: Why \p code is not modeled, if it is not
/// \return Whether all of \p code is modeled
bool remove_asmt::lower_gcc(
  const irep_idt &function_id,
  const code_asm_gcct &code,
  goto_programt &dest,
  std::string &failure)
{
  PRECONDITION(semantics != nullptr);

  if(code.asm_text().id() != ID_string_constant)
  {
    failure = "the template is not a string";
    return false;
  }

  // the semantics read the default dialect (AT&T on x86)
  const irep_idt &dialect = code.get(ID_asm_dialect);
  if(!dialect.empty() && dialect != "att")
  {
    failure = "the template is in the " + id2string(dialect) +
              " dialect (-masm=" + id2string(dialect) + ")";
    return false;
  }

  asm_operandst operands;
  if(!operands.parse(code, semantics.get(), failure))
    return false;

  std::vector<asm_instructiont> instructions;
  if(!split_asm_template(
       id2string(to_string_constant(code.asm_text()).value()),
       semantics->syntax(),
       operands.is_basic ? nullptr : &operands,
       instructions,
       failure))
  {
    return false;
  }

  // GCC may choose a register or memory for the operands whose constraint
  // allows both (such as "rm" and "g"), and the effect of the instructions may
  // depend on the choice: for example, a 32-bit write clears the upper half of
  // a 64-bit register, but not of memory. Lower every combination of choices,
  // and choose one of them nondeterministically.
  std::vector<std::size_t> choices;
  for(std::size_t i = 0; i < operands.operands.size(); ++i)
  {
    const asm_operandt &operand = operands.operands[i];
    if(
      operand.kind == asm_operandt::kindt::REGISTER && operand.may_be_memory &&
      !operand.tied_output.has_value())
    {
      choices.push_back(i);
    }
  }
  const std::size_t max_choices = 3;
  if(choices.size() > max_choices)
  {
    failure = "more than " + std::to_string(max_choices) +
              " operands may be in a register or in memory";
    return false;
  }

  std::list<goto_programt> alternatives;
  for(std::size_t mask = 0; mask < (std::size_t{1} << choices.size()); ++mask)
  {
    asm_operandst alternative = operands;
    for(std::size_t j = 0; j < choices.size(); ++j)
    {
      if(
        (mask & (std::size_t{1} << j)) != 0 &&
        !alternative.memory_alternative(choices[j], failure))
      {
        return false;
      }
    }
    alternatives.emplace_back();
    if(!lower_alternative(
         function_id,
         code,
         alternative,
         instructions,
         alternatives.back(),
         failure))
    {
      return false;
    }
  }

  if(alternatives.size() == 1)
  {
    dest.destructive_append(alternatives.front());
    return true;
  }

  const source_locationt &location = code.source_location();
  const symbolt *function_symbol = symbol_table.lookup(function_id);
  const symbol_exprt choice =
    get_fresh_aux_symbol(
      bool_typet{},
      id2string(function_id),
      "asm_alternative",
      location,
      function_symbol == nullptr || function_symbol->mode.empty()
        ? ID_C
        : function_symbol->mode,
      symbol_table)
      .symbol_expr();
  goto_programt end;
  const auto end_target = end.add(goto_programt::make_skip(location));
  dest.add(goto_programt::make_decl(choice, location));
  while(!alternatives.empty())
  {
    if(alternatives.size() > 1)
    {
      // skip this alternative nondeterministically
      goto_programt next;
      const auto next_target = next.add(goto_programt::make_skip(location));
      dest.add(goto_programt::make_assignment(
        choice, side_effect_expr_nondett{bool_typet{}, location}, location));
      dest.add(goto_programt::make_goto(next_target, choice, location));
      dest.destructive_append(alternatives.front());
      dest.add(goto_programt::make_goto(end_target, location));
      dest.destructive_append(next);
    }
    else
      dest.destructive_append(alternatives.front());
    alternatives.pop_front();
  }
  dest.destructive_append(end);
  dest.add(goto_programt::make_dead(choice, location));

  return true;
}

/// Translates the gcc-style statement \p code, whose operands are
/// \p operands and whose template consists of \p instructions, using the
/// instruction semantics of the architecture.
///
/// \param function_id: Name of function being processed
/// \param code: The inline assembly code statement to translate
/// \param operands: The operands of \p code, with the kind of each chosen
/// \param instructions: The instructions of the template of \p code
/// \param dest: The goto program to append the translation to
/// \param [out] failure: Why \p code is not modeled, if it is not
/// \return Whether all of \p code is modeled
bool remove_asmt::lower_alternative(
  const irep_idt &function_id,
  const code_asm_gcct &code,
  asm_operandst &operands,
  const std::vector<asm_instructiont> &instructions,
  goto_programt &dest,
  std::string &failure)
{
  asm_lowering_contextt ctx{
    symbol_table, function_id, code.source_location(), operands, *semantics};
  if(code.has_goto_target())
    ctx.goto_target = code.goto_target();

  if(!ctx.prepare(instructions))
  {
    failure = ctx.failure;
    return false;
  }

  if(!lower_instructions(instructions, ctx, failure))
    return false;

  if(!ctx.finish(dest))
  {
    failure = ctx.failure;
    return false;
  }

  for(const auto &function : ctx.called_functions)
    goto_functions.function_map.emplace(function, goto_functiont{});

  return true;
}

/// \return The name of the section that the `.section` or `.pushsection`
///   directive \p instruction switches to
static std::string section_name(const asm_instructiont &instruction)
{
  std::string name;
  if(!instruction.operands.empty())
  {
    for(const auto &token : instruction.operands.front())
      name += token.text;
  }
  return name;
}

/// \return The label of the statement that \p token of data in another
///   section refers to, if any. \p labels are the labels that the statement
///   defines.
static std::optional<std::string>
label_reference(const asm_tokent &token, const std::set<std::string> &labels)
{
  if(token.kind == asm_tokent::kindt::C_LABEL)
    return "%l" + std::to_string(token.index);
  if(token.kind == asm_tokent::kindt::LOCAL_LABEL)
    return token.text + (token.backward ? "b" : "f");
  if(token.kind == asm_tokent::kindt::IDENTIFIER && labels.count(token.text))
    return token.text;
  return {};
}

/// Lowers each of \p instructions into \p ctx.
///
/// Code in other sections (`.pushsection`/`.section` until `.popsection`/
/// `.previous`) is not executed in sequence. Instructions there (such as
/// exception fixups, which run when an instruction faults) are not modeled.
/// Data there that refers to a label of the statement (or to a C label of
/// `asm goto`) records the label for run-time patching, as do the Linux
/// kernel's jump tables (`__jump_table`, by which a `jmp` may become a `nop`
/// and vice versa), or as the continuation of a fault, as do exception tables
/// (`__ex_table`); the effect of the statement then depends on data the
/// instructions do not show, so it is not modeled. Exceptions are the lock
/// prefixes recorded in `.smp_locks`, which the kernel replaces by a no-op
/// prefix when it runs on a single processor, where this does not change the
/// effect of the instruction, and sections that the linker discards
/// (`.discard.*`, annotations for objtool). Other data in other sections has
/// no effect on the statement.
///
/// \param instructions: The instructions of the statement
/// \param ctx: The lowering context of the statement
/// \param [out] failure: Why an instruction is not modeled, if one is not
/// \return Whether all \p instructions are modeled
bool remove_asmt::lower_instructions(
  const std::vector<asm_instructiont> &instructions,
  asm_lowering_contextt &ctx,
  std::string &failure)
{
  static const std::set<std::string> no_effect = {
    ".arch_extension",
    ".arch",
    ".cpu",
    ".align",
    ".balign",
    ".p2align",
    ".syntax",
    ".att_syntax"};

  std::set<std::string> labels;
  for(const auto &instruction : instructions)
    labels.insert(instruction.labels.begin(), instruction.labels.end());

  std::vector<std::string> pending_prefixes;
  // the names of the other sections that are active, innermost last
  std::vector<std::string> sections;

  for(const auto &original : instructions)
  {
    asm_instructiont instruction = original;
    const std::string &m = instruction.mnemonic;

    // in any section, as the syntax applies to what follows
    if(m == ".intel_syntax")
    {
      failure = "'" + instruction.text + "' switches to Intel syntax";
      return false;
    }

    if(m == ".pushsection" || m == ".section")
    {
      sections.push_back(section_name(instruction));
      continue;
    }
    if(m == ".popsection" || m == ".previous")
    {
      if(sections.empty())
      {
        failure = "unbalanced " + m;
        return false;
      }
      sections.pop_back();
      continue;
    }
    if(!sections.empty())
    {
      if(!m.empty() && !instruction.is_directive())
      {
        failure = "instruction '" + instruction.text +
                  "' in another section (such as an exception fixup)";
        return false;
      }
      const std::string &section = sections.back();
      if(section == ".smp_locks" || has_prefix(section, ".discard."))
        continue;
      for(const auto &tokens : instruction.operands)
      {
        for(const auto &token : tokens)
        {
          const auto label = label_reference(token, labels);
          if(label.has_value())
          {
            failure = "data in section " + section + " refers to label " +
                      *label +
                      " (as do jump tables, by which the code may be patched "
                      "at run time, and exception tables, by which a fault "
                      "may continue at the label)";
            return false;
          }
        }
      }
      continue;
    }

    for(const auto &label : instruction.labels)
      ctx.define_label(label);
    if(!ctx.failure.empty())
    {
      failure = ctx.failure;
      return false;
    }

    if(m.empty())
    {
      // a prefix on its own, as in "lock; orq ..."
      pending_prefixes.insert(
        pending_prefixes.end(),
        instruction.prefixes.begin(),
        instruction.prefixes.end());
      continue;
    }

    instruction.prefixes.insert(
      instruction.prefixes.begin(),
      pending_prefixes.begin(),
      pending_prefixes.end());
    pending_prefixes.clear();

    if(instruction.is_directive())
    {
      if(no_effect.count(m) != 0)
        continue;
      failure = "unsupported directive '" + instruction.text + "'";
      return false;
    }

    ctx.begin_instruction();
    // semantics may also report a problem via ctx.fail and carry on
    if(!semantics->lower(instruction, ctx) || !ctx.failure.empty())
    {
      failure = ctx.failure.empty()
                  ? "unsupported instruction '" + instruction.text + "'"
                  : ctx.failure + " in '" + instruction.text + "'";
      return false;
    }
    ctx.end_instruction();
  }

  if(!pending_prefixes.empty())
  {
    failure = "prefix without instruction";
    return false;
  }

  if(!sections.empty())
  {
    failure = "unterminated section";
    return false;
  }

  return true;
}

/// Translates the given inline assembly code (in gcc style) to non-assembly
/// goto program instructions, approximating it conservatively if it
/// contains an instruction that is not modeled. If all instructions are
/// modeled, the outputs that the instructions do not write are assigned as
/// described for \ref outputs_of_modeled.
///
/// \param function_id: Name of function being processed
/// \param code: The inline assembly code statement to translate
/// \param dest: The goto program to append the new instructions to
void remove_asmt::process_instruction_gcc(
  const irep_idt &function_id,
  const code_asm_gcct &code,
  goto_programt &dest)
{
  // with the instruction semantics of the architecture
  std::string lowering_failure;
  if(semantics != nullptr)
  {
    goto_programt lowered;
    if(lower_gcc(function_id, code, lowered, lowering_failure))
    {
      dest.destructive_append(lowered);
      return;
    }
  }

  const instructionst instructions =
    parse(to_string_constant(code.asm_text()).value(), ID_gcc);

  goto_programt modeled;
  std::set<std::size_t> written_operands;
  const auto unknown = process_asm(
    instructions,
    modeled,
    [this, &code, &written_operands](
      const irep_idt &command,
      std::size_t pos,
      const assembler_parsert::instructiont &instruction,
      goto_programt &tmp_dest)
    {
      return handle_gcc_command(
        command, pos, instruction, code, written_operands, tmp_dest);
    });

  const namespacet ns{symbol_table};

  std::string reason;
  if(unknown.has_value())
  {
    // why the instruction semantics of the architecture do not model the
    // statement, if they were tried
    reason =
      lowering_failure.empty() ? not_modeled(*unknown) : lowering_failure;
  }
  else if(output_addresses_may_change(code))
  {
    reason =
      "the address of an output operand depends on the program state, and "
      "compilers differ in whether they compute it before or after writing "
      "the other outputs";
  }
  else
  {
    approximate.assign_outputs(
      outputs_of_modeled(code, written_operands, ns),
      modeled,
      function_id,
      code.source_location(),
      dest);

    // none of the modeled instructions jumps
    if(code.has_goto_target())
    {
      const exprt &target = code.goto_target();
      dest.add(goto_programt::make_assignment(
        target, from_integer(0, target.type()), code.source_location()));
    }
    return;
  }

  asm_footprintt footprint;
  if(code.has_goto_target())
    footprint.goto_target = code.goto_target();

  for(const auto &output : code.outputs().operands())
  {
    if(output.operands().size() != 2)
      continue;
    const exprt &constraint = to_binary_expr(output).op0();
    const exprt &lvalue = to_binary_expr(output).op1();
    footprint.writes.push_back(lvalue);
    // in-out operands are also read, and may be addresses
    if(
      constraint.id() == ID_string_constant &&
      id2string(to_string_constant(constraint).value()).find('+') !=
        std::string::npos)
    {
      footprint.reads.push_back(lvalue);
      asm_approximationt::collect_addresses(lvalue, ns, footprint.addresses);
    }
  }

  for(const auto &input : code.inputs().operands())
  {
    if(input.operands().size() != 2)
      continue;
    const exprt &expr = to_binary_expr(input).op1();
    footprint.reads.push_back(expr);
    asm_approximationt::collect_addresses(expr, ns, footprint.addresses);
  }

  for(const auto &clobber : code.clobbers().operands())
  {
    const exprt &name = clobber.id() == ID_gcc_asm_clobbered_register
                          ? to_unary_expr(clobber).op()
                          : clobber;
    if(
      name.id() == ID_string_constant &&
      to_string_constant(name).value() == "memory")
    {
      footprint.arbitrary_memory = true;
    }
  }

  // basic assembly (without operands) may access any memory
  if(
    code.outputs().operands().empty() && code.inputs().operands().empty() &&
    code.clobbers().operands().empty())
  {
    footprint.arbitrary_memory = true;
  }

  approximate_asm(
    function_id,
    code,
    reason,
    footprint,
    "its output operands",
    "the objects reachable from its operands",
    dest);
}

/// \return The index of the operand of \p code referred to as `%N` by the
///   tokens of \p instruction starting at \p pos, if these are the only
///   remaining tokens. Operands are numbered as in gcc: outputs first, then
///   inputs.
static std::optional<std::size_t> gcc_operand_index(
  const code_asm_gcct &code,
  std::size_t pos,
  const assembler_parsert::instructiont &instruction)
{
  if(pos + 1 >= instruction.size() || instruction[pos].id() != "%")
    return {};

  std::size_t index = 0;
  for(++pos; pos < instruction.size(); ++pos)
  {
    const std::string &digit = id2string(instruction[pos].id());
    if(digit.size() != 1 || !isdigit(digit[0]))
      return {};
    index = index * 10 + static_cast<std::size_t>(digit[0] - '0');
  }

  std::size_t remaining = index;
  for(const auto *list : {&code.outputs(), &code.inputs()})
  {
    for(const auto &operand : list->operands())
    {
      if(operand.operands().size() != 2)
        return {};
      if(remaining == 0)
        return index;
      --remaining;
    }
  }

  return {};
}

/// \return The expression of the operand of \p code with index \p index, as
///   returned by \ref gcc_operand_index.
static const exprt &gcc_operand(const code_asm_gcct &code, std::size_t index)
{
  const auto &outputs = code.outputs().operands();
  const exprt &operand = index < outputs.size()
                           ? outputs[index]
                           : code.inputs().operands()[index - outputs.size()];
  return to_binary_expr(operand).op1();
}

/// \return The value of the immediate operand `#N` (decimal or hexadecimal)
///   that the tokens of \p instruction starting at \p pos form, if these are
///   the only remaining tokens.
static std::optional<std::size_t> arm_immediate(
  std::size_t pos,
  const assembler_parsert::instructiont &instruction)
{
  if(pos + 1 >= instruction.size() || instruction[pos].id() != "#")
    return {};

  // the scanner returns digits as single tokens, and the x of a hexadecimal
  // number and the hexadecimal digits following it as an identifier
  std::string text;
  for(++pos; pos < instruction.size(); ++pos)
  {
    const irept &token = instruction[pos];
    text += id2string(
      token.id() == ID_symbol ? token.get(ID_identifier) : token.id());
  }

  int base = 10;
  std::string digits = text;
  if(text.size() > 2 && text[0] == '0' && (text[1] == 'x' || text[1] == 'X'))
  {
    base = 16;
    digits = text.substr(2);
  }
  if(
    digits.empty() || digits.size() > 8 ||
    !std::all_of(
      digits.begin(),
      digits.end(),
      [base](char c)
      {
        const unsigned char u = static_cast<unsigned char>(c);
        return base == 16 ? isxdigit(u) != 0 : isdigit(u) != 0;
      }))
  {
    return {};
  }

  return std::stoul(digits, nullptr, base);
}

/// \return The name of the option of an ARM `dmb` or `dsb` barrier given by
///   the tokens of \p instruction starting at \p pos, which are a name or an
///   immediate (`#11` is `ish`), if these are the only remaining tokens and
///   the immediate is not reserved.
static std::optional<std::string> arm_barrier_option(
  std::size_t pos,
  const assembler_parsert::instructiont &instruction)
{
  if(pos + 1 == instruction.size() && instruction[pos].id() == ID_symbol)
    return id2string(instruction[pos].get(ID_identifier));

  const auto immediate = arm_immediate(pos, instruction);
  if(!immediate.has_value())
    return {};

  // the encodings of the options; the others are reserved
  switch(*immediate)
  {
  case 1:
    return "oshld";
  case 2:
    return "oshst";
  case 3:
    return "osh";
  case 5:
    return "nshld";
  case 6:
    return "nshst";
  case 7:
    return "nsh";
  case 9:
    return "ishld";
  case 10:
    return "ishst";
  case 11:
    return "ish";
  case 13:
    return "ld";
  case 14:
    return "st";
  case 15:
    return "sy";
  default:
    return {};
  }
}

/// Translates a single recognized gcc-style command into \p tmp_dest.
///
/// \param command: The instruction mnemonic to translate
/// \param pos: Index of the token following the command in \p instruction
/// \param instruction: The parsed instruction tokens
/// \param code: The inline assembly code statement being translated
/// \param [out] written_operands: The indices of the operands of \p code
///   that the translation writes are added to this set
/// \param tmp_dest: The goto program to append the translation to
/// \return Whether the command was recognized (and hence modeled)
bool remove_asmt::handle_gcc_command(
  const irep_idt &command,
  std::size_t pos,
  const assembler_parsert::instructiont &instruction,
  const code_asm_gcct &code,
  std::set<std::size_t> &written_operands,
  goto_programt &tmp_dest)
{
  const source_locationt &source_location = code.source_location();
  const bool no_operands = pos == instruction.size();

  auto fence = [&](bool ww, bool rr, bool rw, bool wr, bool cumulative)
  {
    tmp_dest.add(goto_programt::make_other(
      make_fence(source_location, ww, rr, rw, wr, cumulative),
      source_location));
    return true;
  };

  if(
    command == "fstcw" || command == "fnstcw" || command == "fldcw" ||
    command == "stmxcsr" || command == "ldmxcsr") // x86
  {
    const auto index = gcc_operand_index(code, pos, instruction);
    if(!index.has_value())
      return false;
    asm_function_call(
      "__asm_" + id2string(command),
      {address_of_exprt{gcc_operand(code, *index)}},
      source_location,
      tmp_dest);
    if(command != "fldcw" && command != "ldmxcsr")
      written_operands.insert(*index);
    return true;
  }

  if(command == "dmb" || command == "dsb") // ARM
  {
    if(no_operands)
      return fence(true, true, true, true, true);

    // the barrier option selects the accesses being ordered
    const auto barrier_option = arm_barrier_option(pos, instruction);
    if(!barrier_option.has_value())
      return false;
    const std::string &option = *barrier_option;
    if(option == "sy" || option == "ish" || option == "osh" || option == "nsh")
      return fence(true, true, true, true, true);
    else if(has_suffix(option, "ld")) // loads before loads and stores
      return fence(false, true, true, false, true);
    else if(has_suffix(option, "st"))
    {
      // stores before stores; a dsb also waits for the stores to complete
      // before any later instruction executes, which orders them before
      // later loads, too
      return fence(true, false, false, command == "dsb", true);
    }
    else
      return false;
  }

  if(command == "isb") // ARM
  {
    if(!no_operands && arm_barrier_option(pos, instruction) != "sy")
      return false;
    // doesn't do anything by itself, needs to be combined with branch
    return fence(false, false, false, false, false);
  }

  // all other modeled instructions have no operands
  if(!no_operands)
    return false;

  if(command == "mfence" || command == "lfence" || command == "sfence") // x86
  {
    asm_function_call(
      "__asm_" + id2string(command), {}, source_location, tmp_dest);
    return true;
  }
  else if(command == "nop" || command == "pause" || command == "yield")
  {
    // no effect on the C program state
    return true;
  }
  else if(command == ID_sync || command == "hwsync") // Power
    return fence(true, true, true, true, true);
  else if(command == ID_lwsync) // Power: everything but store-load
    return fence(true, true, true, false, true);
  else if(command == "eieio") // Power: orders stores
    return fence(true, false, false, false, true);
  else if(command == ID_isync) // Power
  {
    // doesn't do anything by itself, needs to be combined with branch
    return fence(false, false, false, false, false);
  }
  else
    return false;
}

/// Translates the given inline assembly code (in msc style) to non-assembly
/// goto program instructions, approximating it conservatively if it
/// contains an instruction that is not modeled.
///
/// \param function_id: Name of function being processed
/// \param code: The inline assembly code statement to translate
/// \param dest: The goto program to append the new instructions to
void remove_asmt::process_instruction_msc(
  const irep_idt &function_id,
  const code_asmt &code,
  goto_programt &dest)
{
  const instructionst instructions =
    parse(to_string_constant(code.op0()).value(), ID_msc);

  const auto unknown = process_asm(
    instructions,
    dest,
    [this, &code, &function_id](
      const irep_idt &command,
      std::size_t pos,
      const assembler_parsert::instructiont &instruction,
      goto_programt &tmp_dest)
    {
      return handle_msc_command(
        command, pos, instruction, function_id, code, tmp_dest);
    });

  if(!unknown.has_value())
    return;

  // MSVC-style blocks have no operand interface: any variable named in the
  // block may be read or written, and so may any memory. As C names may be
  // shadowed, every local variable of the function with that name is
  // considered.
  const namespacet ns{symbol_table};
  asm_footprintt footprint;
  footprint.arbitrary_memory = true;

  const std::string local_prefix = id2string(function_id) + "::";
  std::set<irep_idt> names;
  for(const auto &instruction : instructions)
  {
    for(const auto &token : instruction)
    {
      // a member of a struct or union, as in s.a, is part of the variable s
      if(token.id() == ID_symbol)
      {
        const std::string &identifier = id2string(token.get(ID_identifier));
        names.insert(identifier.substr(0, identifier.find('.')));
      }
    }
  }

  for(const auto &name : names)
  {
    for(const auto &entry : equal_range(symbol_table.symbol_base_map, name))
    {
      const symbolt &symbol = symbol_table.lookup_ref(entry.second);
      if(
        !symbol.is_lvalue || symbol.is_type || symbol.is_macro ||
        symbol.type.id() == ID_code || symbol.is_static_lifetime ||
        !has_prefix(id2string(symbol.name), local_prefix))
      {
        continue;
      }
      footprint.writes.push_back(symbol.symbol_expr());
      asm_approximationt::collect_addresses(
        symbol.symbol_expr(), ns, footprint.addresses);
    }
  }

  approximate_asm(
    function_id,
    code,
    not_modeled(*unknown),
    footprint,
    "the local variables it names",
    "the objects reachable from these",
    dest);
}

/// Translates a single recognized msc-style command into \p tmp_dest.
///
/// \param command: The instruction mnemonic to translate
/// \param pos: Index of the token following the command in \p instruction
/// \param instruction: The parsed instruction tokens
/// \param function_id: Name of function being processed
/// \param code: The inline assembly code statement being translated
/// \param tmp_dest: The goto program to append the translation to
/// \return Whether the command was recognized (and hence modeled)
bool remove_asmt::handle_msc_command(
  const irep_idt &command,
  std::size_t pos,
  const assembler_parsert::instructiont &instruction,
  const irep_idt &function_id,
  const code_asmt &code,
  goto_programt &tmp_dest)
{
  const bool no_operands = pos == instruction.size();

  if(
    command == "fstcw" || command == "fnstcw" || command == "fldcw" ||
    command == "stmxcsr" || command == "ldmxcsr") // x86
  {
    if(pos + 1 != instruction.size() || instruction[pos].id() != ID_symbol)
      return false;

    // the variable of that name: a local variable (or parameter) of the
    // function or a global one; if there are several of them (shadowing), it
    // is not known which one is in scope
    const irep_idt &name = instruction[pos].get(ID_identifier);
    const std::string local_prefix = id2string(function_id) + "::";
    std::optional<irep_idt> variable;
    for(const auto &entry : equal_range(symbol_table.symbol_base_map, name))
    {
      const symbolt &symbol = symbol_table.lookup_ref(entry.second);
      if(
        !symbol.is_lvalue || symbol.is_type || symbol.is_macro ||
        symbol.type.id() == ID_code)
      {
        continue;
      }
      if(
        entry.second == name ||
        has_prefix(id2string(entry.second), local_prefix))
      {
        if(variable.has_value())
          return false;
        variable = entry.second;
      }
    }

    if(!variable.has_value())
      return false;

    const exprt arg =
      address_of_exprt{symbol_table.lookup_ref(*variable).symbol_expr()};

    asm_function_call(
      "__asm_" + id2string(command), {arg}, code.source_location(), tmp_dest);
  }
  else if(
    no_operands &&
    (command == "mfence" || command == "lfence" || command == "sfence")) // x86
  {
    asm_function_call(
      "__asm_" + id2string(command), {}, code.source_location(), tmp_dest);
  }
  else if(no_operands && (command == "nop" || command == "pause"))
  {
    // no effect on the C program state
  }
  else
    return false;

  return true;
}

/// Replaces inline assembly instructions in the goto function by non-assembly
/// goto program instructions
///
/// \param function_id: Name of function being processed
/// \param goto_function: The goto function
void remove_asmt::process_function(
  const irep_idt &function_id,
  goto_functionst::goto_functiont &goto_function)
{
  bool did_something = false;

  Forall_goto_program_instructions(it, goto_function.body)
  {
    if(it->is_other() && it->get_other().get_statement() == ID_asm)
    {
      goto_programt tmp_dest;
      process_instruction(function_id, *it, tmp_dest);
      it->turn_into_skip();
      did_something = true;

      goto_programt::targett next = it;
      next++;

      goto_function.body.destructive_insert(next, tmp_dest);
    }
  }

  if(did_something)
    remove_skip(goto_function.body);
}

/// \copybrief remove_asm(goto_modelt &, message_handlert &)
///
/// \param goto_functions: The goto functions
/// \param symbol_table: The symbol table
/// \param message_handler: Message handler
void remove_asm(
  goto_functionst &goto_functions,
  symbol_tablet &symbol_table,
  message_handlert &message_handler)
{
  remove_asmt rem(symbol_table, goto_functions, message_handler);
  rem();
}

/// Replaces inline assembly instructions in the goto program (i.e.,
/// instructions of kind `OTHER` with a `code` member of type `code_asmt`) with
/// an appropriate (sequence of) non-assembly goto program instruction(s).
/// Statements that contain an instruction that is not modeled are
/// approximated conservatively: everything they may change is assigned a
/// nondeterministic value (see \ref asm_approximationt).
///
/// \param goto_model: The goto model
/// \param message_handler: Message handler
void remove_asm(goto_modelt &goto_model, message_handlert &message_handler)
{
  remove_asm(
    goto_model.goto_functions, goto_model.symbol_table, message_handler);
}

bool has_asm(const goto_functionst &goto_functions)
{
  for(auto &function_it : goto_functions.function_map)
    for(auto &instruction : function_it.second.body.instructions)
      if(
        instruction.is_other() &&
        instruction.get_other().get_statement() == ID_asm)
      {
        return true;
      }

  return false;
}

bool has_asm(const goto_modelt &goto_model)
{
  return has_asm(goto_model.goto_functions);
}
