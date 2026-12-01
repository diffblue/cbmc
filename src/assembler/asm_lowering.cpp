/*******************************************************************\

Module: Inline assembly: lowering context

Author: Michael Tautschnig

\*******************************************************************/

/// \file
/// The state of lowering one inline assembly statement

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/fresh_symbol.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/replace_symbol.h>
#include <util/simplify_expr.h>
#include <util/std_code.h>
#include <util/symbol_table_base.h>

#include "asm_approximation.h"
#include "asm_semantics.h"

#include <algorithm>
#include <set>

asm_lowering_contextt::asm_lowering_contextt(
  symbol_table_baset &_symbol_table,
  const irep_idt &_function_id,
  const source_locationt &_source_location,
  asm_operandst &_operands,
  const asm_semanticst &_semantics)
  : ns(_symbol_table),
    operands(_operands),
    semantics(_semantics),
    goto_target(nil_exprt{}),
    symbol_table(_symbol_table),
    function_id(_function_id),
    statement_location(_source_location),
    location(_source_location)
{
  // The generated code models the hardware, where arithmetic wraps around
  // and shifts are defined for all distances: the checks for undefined
  // behaviour of C do not apply. Checks of memory accesses still do.
  for(const char *check :
      {"signed-overflow-check",
       "unsigned-overflow-check",
       "pointer-overflow-check",
       "conversion-check",
       "undefined-shift-check",
       "float-overflow-check",
       "nan-check"})
  {
    location.add_pragma(std::string{"disable:"} + check);
  }

  const symbolt *function_symbol = symbol_table.lookup(function_id);
  mode = function_symbol == nullptr || function_symbol->mode.empty()
           ? ID_C
           : function_symbol->mode;
}

symbol_exprt
asm_lowering_contextt::temporary(const typet &type, const std::string &suffix)
{
  const symbolt &symbol = get_fresh_aux_symbol(
    type,
    id2string(function_id),
    "asm_" + suffix,
    location,
    mode,
    symbol_table);
  declared.push_back(symbol.symbol_expr());
  return symbol.symbol_expr();
}

symbol_exprt asm_lowering_contextt::instruction_temporary(
  const exprt &value,
  const std::string &suffix)
{
  const symbol_exprt t = temporary(value.type(), suffix);
  instruction_temporaries.insert(t.identifier());
  assign(t, value);
  return t;
}

symbol_exprt
asm_lowering_contextt::hardware_register(const std::string &canonical)
{
  auto it = registers.find(canonical);
  if(it != registers.end())
    return it->second;

  const symbol_exprt reg =
    temporary(unsignedbv_typet{semantics.register_width()}, canonical);
  registers.emplace(canonical, reg);
  // unless an operand initialises it (see prepare); it was unknown at all
  // positions lowered so far
  mark_unknown(reg.identifier());
  for(auto &branch : pending)
    branch.unknown.insert(reg.identifier());
  for(auto &label : unknown_at_label)
    label.second.insert(reg.identifier());
  return reg;
}

const irep_idt asm_lowering_contextt::unknown_memory = "asm::memory";

void asm_lowering_contextt::mark_unknown(const irep_idt &identifier)
{
  unknown.insert(identifier);
  ever_unknown.insert(identifier);
}

bool asm_lowering_contextt::depends_on_unknown(const exprt &expr) const
{
  return has_subexpr(
    expr,
    [this](const exprt &e)
    {
      if(e.id() == ID_symbol)
        return unknown.count(to_symbol_expr(e).identifier()) != 0;
      // nondeterministic Booleans (such as undefined flags) cannot be
      // addresses
      if(e.id() == ID_side_effect)
        return to_side_effect_expr(e).get_statement() == ID_nondet &&
               e.type().id() != ID_bool;
      if(e.id() == ID_dereference)
        return unknown.count(unknown_memory) != 0;
      return false;
    });
}

bool asm_lowering_contextt::check_unknown_at_target(
  goto_programt::const_targett target,
  const std::set<irep_idt> &at_branch)
{
  const auto entry = unknown_at_label.find(&*target);
  INVARIANT(
    entry != unknown_at_label.end(), "branch targets are label definitions");
  if(!std::includes(
       entry->second.begin(),
       entry->second.end(),
       at_branch.begin(),
       at_branch.end()))
  {
    return fail(
      "branch with values that are not modeled to code that relies on them");
  }
  return true;
}

symbol_exprt asm_lowering_contextt::flag(const std::string &name)
{
  auto it = flags.find(name);
  if(it != flags.end())
    return it->second;

  const symbol_exprt f = temporary(bool_typet{}, "flag_" + name);
  flags.emplace(name, f);
  return f;
}

const symbol_exprt &
asm_lowering_contextt::operand_storage(std::size_t index) const
{
  return storage.at(index);
}

const symbol_exprt &
asm_lowering_contextt::operand_address(std::size_t index) const
{
  return addresses.at(index);
}

const exprt &asm_lowering_contextt::operand_immediate(std::size_t index) const
{
  return immediates.at(index);
}

std::size_t asm_lowering_contextt::operand_width(std::size_t index) const
{
  return width(operands.operands.at(index).expr.type());
}

void asm_lowering_contextt::assign(const exprt &lhs, const exprt &rhs)
{
  for(const auto &entry : registers)
  {
    if(lhs == entry.second)
      written_registers.insert(entry.first);
  }

  note_reads(rhs);
  if(lhs.id() == ID_symbol)
  {
    const irep_idt &identifier = to_symbol_expr(lhs).identifier();
    const auto output = outputs_to_watch.find(identifier);
    if(output != outputs_to_watch.end())
      first_write.emplace(output->second, current_instruction());
    const auto input = inputs_to_watch.find(identifier);
    if(input != inputs_to_watch.end())
    {
      fail(
        "writes input operand %" + std::to_string(input->second) +
        ", which GCC assumes to be unchanged (and may hold in the register of "
        "another input with the same value)");
    }
  }
  else
    note_reads(lhs);

  const bool unknown_value = depends_on_unknown(rhs);
  if(lhs.id() == ID_symbol)
  {
    const irep_idt &identifier = to_symbol_expr(lhs).identifier();
    if(unknown_value)
      mark_unknown(identifier);
    else if(conditional_depth == 0)
      unknown.erase(identifier);
  }
  else if(unknown_value)
  {
    // memory, which is never known again
    mark_unknown(unknown_memory);
  }

  body.add(goto_programt::make_assignment(lhs, rhs, location));
}

void asm_lowering_contextt::note_reads(const exprt &expr)
{
  if(inputs_to_watch.empty())
    return;
  for(auto it = expr.depth_cbegin(); it != expr.depth_cend(); ++it)
  {
    if(it->id() != ID_symbol)
      continue;
    const auto input = inputs_to_watch.find(to_symbol_expr(*it).identifier());
    if(input != inputs_to_watch.end())
      last_read[input->second] = current_instruction();
  }
}

void asm_lowering_contextt::note_branch(
  std::size_t branch,
  goto_programt::const_targett target)
{
  const auto entry = label_index.find(&*target);
  INVARIANT(entry != label_index.end(), "branch targets are label definitions");
  if(entry->second > branch)
    return; // forward
  last_backward_branch = std::max(last_backward_branch.value_or(0), branch);
  first_backward_target =
    std::min(first_backward_target.value_or(entry->second), entry->second);
}

bool asm_lowering_contextt::check_operand_contract()
{
  for(const auto &write : first_write)
  {
    const asm_operandt &output = operands.operands[write.first];
    // A live-in output (with a + constraint, or initialised by an input)
    // holds its own value when the statement starts; GCC gives its register
    // to another operand only if it knows that both hold the same value, which
    // its register allocator only knows for values of the same machine mode.
    const symbol_exprt &output_storage = storage.at(write.first);
    bool live_in = output.is_read;
    std::set<std::size_t> live_in_widths{width(output.expr.type())};
    for(std::size_t i = operands.number_of_outputs;
        i < operands.operands.size();
        ++i)
    {
      const auto s = storage.find(i);
      if(s != storage.end() && s->second == output_storage)
      {
        live_in = true;
        live_in_widths.insert(width(operands.operands[i].expr.type()));
      }
    }

    for(const auto &read : last_read)
    {
      const asm_operandt &input = operands.operands[read.first];
      const bool is_address = input.kind == asm_operandt::kindt::MEMORY;
      const std::size_t input_width =
        is_address ? config.ansi_c.pointer_width : width(input.expr.type());
      if(live_in && live_in_widths.count(input_width) == 0)
        continue;

      // the read follows the write in sequence, or in a later iteration of a
      // loop formed by a backward branch
      const bool later =
        read.second > write.second || (last_backward_branch.has_value() &&
                                       write.second <= *last_backward_branch &&
                                       read.second >= *first_backward_target);
      if(later)
      {
        return fail(
          "output operand %" + std::to_string(write.first) +
          ", which has no earlyclobber modifier '&', is written before " +
          (is_address ? "the address of memory operand %" : "input operand %") +
          std::to_string(read.first) +
          " is read, and GCC may allocate both to the same register");
      }
    }
  }
  return true;
}

void asm_lowering_contextt::begin_instruction()
{
  ++instructions_begun;
  atomic = false;
  if(body.instructions.empty())
    instruction_start.reset();
  else
    instruction_start = std::prev(body.instructions.end());
}

void asm_lowering_contextt::end_instruction()
{
  std::optional<std::optional<goto_programt::targett>> start;
  if(exclusive_ends)
    start = ended_exclusive_start;
  else if(atomic)
    start = instruction_start;
  exclusive_ends = false;
  atomic = false;

  if(!start.has_value())
    return;

  const goto_programt::targett first =
    start->has_value() ? std::next(**start) : body.instructions.begin();
  body.insert_before(first, goto_programt::make_atomic_begin(location));
  body.add(goto_programt::make_atomic_end(location));
}

void asm_lowering_contextt::begin_exclusive()
{
  exclusive_start = instruction_start;
  monitor_cleared = false;
}

void asm_lowering_contextt::end_exclusive()
{
  PRECONDITION(exclusive_open());
  ended_exclusive_start = *exclusive_start;
  exclusive_ends = true;
  exclusive_start.reset();
}

void asm_lowering_contextt::clear_exclusive()
{
  exclusive_start.reset();
  monitor_cleared = true;
}

void asm_lowering_contextt::assume(const exprt &condition)
{
  note_reads(condition);
  body.add(goto_programt::make_assumption(condition, location));
}

void asm_lowering_contextt::add(goto_programt::instructiont instruction)
{
  body.add(std::move(instruction));
}

void asm_lowering_contextt::fence(
  bool ww,
  bool rr,
  bool rw,
  bool wr,
  bool cumulative)
{
  codet code_fence(ID_fence);
  code_fence.add_source_location() = location;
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
    if(rr)
      code_fence.set(ID_RRcumul, true);
    if(rw)
      code_fence.set(ID_RWcumul, true);
    if(wr)
      code_fence.set(ID_WRcumul, true);
  }
  body.add(goto_programt::make_other(code_fence, location));
}

void asm_lowering_contextt::call(
  const irep_idt &function,
  const exprt::operandst &arguments)
{
  const typet void_pointer = pointer_type(empty_typet{});

  exprt::operandst args;
  for(const auto &arg : arguments)
  {
    note_reads(arg);
    args.push_back(typecast_exprt::conditional_cast(arg, void_pointer));
  }

  code_typet type{
    code_typet::parameterst{args.size(), code_typet::parametert{void_pointer}},
    empty_typet{}};

  if(!symbol_table.has_symbol(function))
  {
    symbolt symbol{function, type, ID_C};
    symbol.base_name = function;
    symbol_table.add(symbol);
  }

  called_functions.push_back(function);

  body.add(goto_programt::make_function_call(
    code_function_callt{
      symbol_exprt{function, type}.with_source_location(location),
      std::move(args)},
    location));
}

exprt asm_lowering_contextt::nondet(const typet &type) const
{
  return side_effect_expr_nondett{type, location};
}

exprt asm_lowering_contextt::memory(const exprt &address, std::size_t w)
{
  if(depends_on_unknown(address))
    fail(
      "memory access at an address computed from a value that is not "
      "modeled (such as a register that the statement does not "
      "initialise, which may hold a register variable)");

  const pointer_typet target = pointer_type(unsignedbv_typet{w});
  exprt pointer = address;
  if(address.type().id() != ID_pointer)
  {
    // an address held in a register
    pointer = typecast_exprt{
      typecast_exprt::conditional_cast(
        address, unsignedbv_typet{config.ansi_c.pointer_width}),
      target};
  }
  else
    pointer = typecast_exprt::conditional_cast(address, target);

  return dereference_exprt{pointer};
}

std::size_t asm_lowering_contextt::width(const typet &type) const
{
  const typet &t =
    type.id() == ID_c_enum_tag ? ns.follow_tag(to_c_enum_tag_type(type)) : type;

  if(t.id() == ID_pointer)
    return config.ansi_c.pointer_width;

  if(t.id() == ID_bool)
    return 1;

  if(
    t.id() == ID_unsignedbv || t.id() == ID_signedbv || t.id() == ID_c_bool ||
    t.id() == ID_bv || t.id() == ID_c_bit_field || t.id() == ID_c_enum)
  {
    const auto bits = pointer_offset_bits(t, ns);
    if(bits.has_value())
      return numeric_cast_v<std::size_t>(*bits);
  }

  return 0;
}

exprt asm_lowering_contextt::to_bits(const exprt &value, std::size_t w) const
{
  const std::size_t own = width(value.type());
  if(own == 0)
    return nil_exprt{};

  exprt bits;
  if(value.type().id() == ID_bool)
  {
    bits = if_exprt{
      value,
      from_integer(1, unsignedbv_typet{1}),
      from_integer(0, unsignedbv_typet{1})};
  }
  else
    bits = typecast_exprt::conditional_cast(value, unsignedbv_typet{own});

  return typecast_exprt::conditional_cast(bits, unsignedbv_typet{w});
}

exprt asm_lowering_contextt::from_bits(const exprt &bits, const typet &type)
  const
{
  const std::size_t own = width(type);
  PRECONDITION(own != 0);

  const exprt resized =
    typecast_exprt::conditional_cast(bits, unsignedbv_typet{own});

  if(type.id() == ID_bool)
    return notequal_exprt{resized, from_integer(0, resized.type())};

  return typecast_exprt::conditional_cast(resized, type);
}

bool asm_lowering_contextt::prepare(
  const std::vector<asm_instructiont> &instructions)
{
  const std::size_t register_width = semantics.register_width();

  semantics_state = semantics.make_state(instructions);

  // The register that holds operand i: that of the output it is tied to, if
  // any, and that of operands bound to the same register by their constraint.
  auto register_of = [this](std::size_t i)
  {
    const std::size_t owner = operands.operands[i].tied_output.value_or(i);
    const std::string &fixed = operands.operands[owner].fixed_register;
    return fixed.empty() ? "operand " + std::to_string(owner)
                         : "register " + fixed;
  };

  // The number of low-order bits of each register that may be read. Bits of
  // an input operand's register above its natural width are unspecified: if
  // they may be read, they must be nondeterministic (see below).
  std::map<std::string, std::size_t> read_bits;
  auto note_read = [&read_bits](const std::string &reg, std::size_t bits)
  {
    std::size_t &entry = read_bits[reg];
    entry = std::max(entry, bits);
  };
  for(const auto &instruction : instructions)
  {
    for(const auto &tokens : instruction.operands)
    {
      for(const auto &token : tokens)
      {
        if(
          token.kind == asm_tokent::kindt::OPERAND &&
          token.index < operands.operands.size() &&
          operands.operands[token.index].kind == asm_operandt::kindt::REGISTER)
        {
          note_read(
            register_of(token.index),
            semantics.reference_bits(
              token.modifier,
              width(operands.operands[token.index].expr.type())));
        }
        else if(token.kind == asm_tokent::kindt::IDENTIFIER)
        {
          // a register read by name
          const std::string canonical =
            semantics.canonical_register(token.text);
          if(!canonical.empty())
          {
            note_read(
              "register " + canonical,
              semantics.register_name_bits(token.text));
          }
        }
      }
    }
    for(const auto &canonical : semantics.implicit_reads(instruction))
      note_read("register " + canonical, register_width);
  }
  // the outputs, which are assigned from their registers
  for(std::size_t i = 0; i < operands.number_of_outputs; ++i)
  {
    if(operands.operands[i].kind == asm_operandt::kindt::REGISTER)
      note_read(register_of(i), width(operands.operands[i].expr.type()));
  }

  if(goto_target.is_not_nil())
  {
    prologue.add(goto_programt::make_assignment(
      goto_target, from_integer(0, goto_target.type()), location));
  }

  for(std::size_t i = 0; i < operands.operands.size(); ++i)
  {
    const asm_operandt &operand = operands.operands[i];

    switch(operand.kind)
    {
    case asm_operandt::kindt::REGISTER:
    {
      const std::size_t w = width(operand.expr.type());
      if(w == 0 || w > register_width)
      {
        return fail(
          "operand " + std::to_string(i) +
          " does not fit into a general-purpose register");
      }

      symbol_exprt s =
        operand.tied_output.has_value() ? storage.at(*operand.tied_output)
        : !operand.fixed_register.empty()
          ? hardware_register(operand.fixed_register)
          : temporary(
              unsignedbv_typet{register_width}, "op" + std::to_string(i));
      storage.emplace(i, s);

      if(!operand.is_read)
      {
        // until the instructions write it; if an input is tied to it, it is
        // initialised with that input below
        mark_unknown(s.identifier());
      }
      else
      {
        // evaluate the C expression, with the checks that apply to it
        code_expressiont evaluate{operand.expr};
        evaluate.add_source_location() = statement_location;
        prologue.add(goto_programt::make_other(evaluate, statement_location));

        // The value, zero-extended to the register width.
        const exprt value = to_bits(operand.expr, register_width);

        if(w < register_width && read_bits[register_of(i)] > w)
        {
          // The bits above the operand's width, which are unspecified, may
          // be read. Model them non-deterministically by keeping the
          // (uninitialised) upper bits of the register.
          const mp_integer mask = power(2, w) - 1;
          prologue.add(goto_programt::make_assignment(
            s,
            bitor_exprt{
              bitand_exprt{
                s, from_integer(power(2, register_width) - 1 - mask, s.type())},
              value},
            location));
          mark_unknown(s.identifier());
        }
        else
        {
          // The bits above the operand's width are not read, so
          // zero-extension is exact. Unlike the merge above, the register is
          // then a plain function of the input, so when the input is a
          // constant the register stays a constant and symex constant
          // propagation keeps working. (The merge would make, for example, a
          // spinlock word written through the operand symbolic, forcing symex
          // to unwind the lock's spin loops to the unwinding bound.)
          prologue.add(goto_programt::make_assignment(s, value, location));
          unknown.erase(s.identifier());
        }
      }
      break;
    }

    case asm_operandt::kindt::MEMORY:
    {
      exprt object = operand.expr;
      if(!operand.is_output && !operand.is_lvalue())
      {
        // an input that GCC places in memory of its own (for a constraint
        // such as "rm"), with the checks that apply to the C expression
        object = temporary(operand.expr.type(), "mem" + std::to_string(i));
        prologue.add(goto_programt::make_assignment(
          object, operand.expr, statement_location));
      }
      const symbol_exprt a =
        temporary(pointer_type(object.type()), "addr" + std::to_string(i));
      addresses.emplace(i, a);
      prologue.add(
        goto_programt::make_assignment(a, address_of_exprt{object}, location));
      break;
    }

    case asm_operandt::kindt::IMMEDIATE:
      if(width(operand.expr.type()) == 0)
        return fail("immediate operand " + std::to_string(i) + " not scalar");
      immediates.emplace(i, operand.expr);
      break;

    case asm_operandt::kindt::FLAG_OUTPUT:
      break;
    }
  }

  // the operands that GCC's operand contract is about (see
  // check_operand_contract)
  std::set<irep_idt> output_registers;
  for(std::size_t i = 0; i < operands.number_of_outputs; ++i)
  {
    const asm_operandt &operand = operands.operands[i];
    if(operand.kind != asm_operandt::kindt::REGISTER)
      continue;
    output_registers.insert(storage.at(i).identifier());
    if(!operand.earlyclobber)
      outputs_to_watch.emplace(storage.at(i).identifier(), i);
  }
  for(std::size_t i = 0; i < operands.operands.size(); ++i)
  {
    const asm_operandt &operand = operands.operands[i];
    if(operand.kind == asm_operandt::kindt::MEMORY)
      inputs_to_watch.emplace(addresses.at(i).identifier(), i);
    else if(
      i >= operands.number_of_outputs &&
      operand.kind == asm_operandt::kindt::REGISTER &&
      output_registers.count(storage.at(i).identifier()) == 0)
    {
      inputs_to_watch.emplace(storage.at(i).identifier(), i);
    }
  }

  return true;
}

void asm_lowering_contextt::define_label(const std::string &name)
{
  // a jump to the label would bypass the start of an open exclusive access
  // region
  abandon_exclusive();
  // a branch to the label may skip the instruction that cleared the
  // exclusive monitor
  monitor_cleared = false;
  const auto t = body.add(goto_programt::make_skip(location));
  // Join the forward branches to the label lowered so far. Backward branches,
  // lowered later, are checked against the result (check_unknown_at_target).
  const bool numeric =
    !name.empty() &&
    std::all_of(
      name.begin(), name.end(), [](char c) { return c >= '0' && c <= '9'; });
  const std::size_t definitions = numeric ? numeric_labels[name].size() : 0;
  for(const auto &branch : pending)
  {
    if(
      branch.label == name && branch.numeric == numeric &&
      (!numeric || branch.definitions_before == definitions))
    {
      unknown.insert(branch.unknown.begin(), branch.unknown.end());
    }
  }
  unknown_at_label[&*t] = unknown;
  label_index[&*t] = instructions_begun;
  label_instructions.insert(&*t);
  if(numeric)
    numeric_labels[name].push_back(t);
  else
    label_definitions[name] = t;
}

void asm_lowering_contextt::record_store_exclusive(const symbol_exprt &success)
{
  const goto_programt::targett first = instruction_start.has_value()
                                         ? std::next(*instruction_start)
                                         : body.instructions.begin();
  last_store_exclusive =
    store_exclusivet{first, std::prev(body.instructions.end()), success};
}

bool asm_lowering_contextt::implies_store_failure(const exprt &condition) const
{
  if(!last_store_exclusive.has_value())
    return false;

  // Express the condition in terms of the values after the store-exclusive,
  // substituting the assignments of the straight-line code after it.
  exprt e = condition;
  for(auto it = body.instructions.end();
      it != std::next(last_store_exclusive->last);)
  {
    --it;
    if(it->is_assign())
    {
      if(it->assign_lhs().id() == ID_symbol)
      {
        replace_symbolt replace;
        replace.insert(to_symbol_expr(it->assign_lhs()), it->assign_rhs());
        replace(e);
      }
    }
    else if(!it->is_skip() && !it->is_other() && !it->is_atomic_end())
      return false;
  }
  // and of the store-exclusive's own code, which ends with the status
  for(auto it = std::next(last_store_exclusive->last);
      it != last_store_exclusive->first;)
  {
    --it;
    if(
      it->is_assign() && it->assign_lhs().id() == ID_symbol &&
      it->assign_lhs() != last_store_exclusive->success)
    {
      replace_symbolt replace;
      replace.insert(to_symbol_expr(it->assign_lhs()), it->assign_rhs());
      replace(e);
    }
  }

  // with a successful store, the branch must not be taken
  replace_symbolt success;
  success.insert(last_store_exclusive->success, true_exprt{});
  success(e);
  return simplify_expr(e, ns) == false;
}

bool asm_lowering_contextt::restartable(goto_programt::targett label) const
{
  if(!last_store_exclusive.has_value())
    return false;

  // the instructions in conditionally executed code, up to its end
  std::set<const goto_programt::instructiont *> conditional_ends;
  bool store_seen = false, in_store = false;
  std::set<irep_idt> read_first, written, conditionally_written;
  // An instruction temporary is read only by its instruction, after the
  // instruction wrote it: its value never flows from one attempt to the next
  // or out of the loop, even if it is written conditionally.
  auto reads = [&](const exprt &expr)
  {
    find_symbols_sett symbols;
    find_symbols(expr, symbols);
    for(const auto &id : symbols)
    {
      if(written.count(id) == 0 && instruction_temporaries.count(id) == 0)
        read_first.insert(id);
    }
  };

  for(auto it = std::next(label); it != body.instructions.end(); ++it)
  {
    const goto_programt::instructiont *const instruction = &*it;
    if(it == last_store_exclusive->first)
    {
      store_seen = true;
      in_store = true;
    }
    conditional_ends.erase(instruction);
    const bool conditional = !conditional_ends.empty();

    if(
      label_instructions.count(instruction) != 0 ||
      branch_instructions.count(instruction) != 0 || it->is_function_call())
    {
      return false;
    }

    if(it->is_goto())
    {
      // conditionally executed code within an instruction, which skips
      // forward
      reads(it->condition());
      conditional_ends.insert(&*it->get_target());
    }
    else if(it->is_assign())
    {
      reads(it->assign_rhs());
      const exprt &lhs = it->assign_lhs();
      if(lhs.id() == ID_symbol)
      {
        const irep_idt &id = to_symbol_expr(lhs).identifier();
        if(instruction_temporaries.count(id) == 0)
          (conditional ? conditionally_written : written).insert(id);
      }
      else
      {
        // only the store-exclusive writes memory, and only when it succeeds
        if(!in_store)
          return false;
        reads(lhs);
      }
    }
    else if(it->is_assume() || it->is_assert())
      reads(it->condition());
    else if(
      !it->is_skip() && !it->is_atomic_begin() && !it->is_atomic_end() &&
      !(it->is_other() && it->get_other().get_statement() == ID_fence))
    {
      return false;
    }

    if(it == last_store_exclusive->last)
      in_store = false;
  }

  if(!store_seen || !conditional_ends.empty())
    return false;

  // Every attempt writes all it writes, and does not depend on what an
  // earlier attempt wrote.
  for(const auto &id : conditionally_written)
  {
    if(written.count(id) == 0)
      return false;
  }
  for(const auto &id : read_first)
  {
    if(written.count(id) != 0 || conditionally_written.count(id) != 0)
      return false;
  }
  return true;
}

bool asm_lowering_contextt::retry_branch(
  const asm_tokent &target,
  const exprt &condition)
{
  std::optional<goto_programt::targett> label;
  if(
    target.kind == asm_tokent::kindt::LOCAL_LABEL && target.backward &&
    !numeric_labels[target.text].empty())
  {
    label = numeric_labels[target.text].back();
  }
  else if(target.kind == asm_tokent::kindt::IDENTIFIER)
  {
    auto it = label_definitions.find(target.text);
    if(it != label_definitions.end())
      label = it->second;
  }

  if(
    !label.has_value() || exclusive_open() || !restartable(*label) ||
    !implies_store_failure(condition))
  {
    return branch(target, condition);
  }

  // The attempts that fail have no effect: consider the one that succeeds.
  // The hardware still loops, so an output that the loop writes before the
  // next attempt reads an input may break GCC's operand contract.
  note_branch(current_instruction(), *label);
  assume(not_exprt{condition});
  return true;
}

bool asm_lowering_contextt::branch(
  const asm_tokent &target,
  const exprt &condition)
{
  note_reads(condition);
  // the atomic section of an exclusive access region cannot extend to the
  // branch target
  abandon_exclusive();

  if(target.kind == asm_tokent::kindt::C_LABEL)
  {
    if(goto_target.is_nil())
      return fail("branch to a C label without asm goto");

    assign(
      goto_target,
      if_exprt{
        condition,
        from_integer(target.index + 1, goto_target.type()),
        goto_target});
    exit_branches.push_back(
      body.add(goto_programt::make_incomplete_goto(condition, location)));
    branch_instructions.insert(&*exit_branches.back());
    return true;
  }

  if(target.kind == asm_tokent::kindt::LOCAL_LABEL)
  {
    const auto &definitions = numeric_labels[target.text];
    if(target.backward)
    {
      if(definitions.empty())
        return fail("undefined label " + target.text + "b");
      if(!check_unknown_at_target(definitions.back(), unknown))
        return false;
      note_branch(current_instruction(), definitions.back());
      branch_instructions.insert(&*body.add(
        goto_programt::make_goto(definitions.back(), condition, location)));
      return true;
    }

    pending.push_back(
      {body.add(goto_programt::make_incomplete_goto(condition, location)),
       target.text,
       definitions.size(),
       true,
       true,
       unknown,
       current_instruction()});
    branch_instructions.insert(&*pending.back().instruction);
    return true;
  }

  if(target.kind == asm_tokent::kindt::IDENTIFIER)
  {
    pending.push_back(
      {body.add(goto_programt::make_incomplete_goto(condition, location)),
       target.text,
       0,
       true,
       false,
       unknown,
       current_instruction()});
    branch_instructions.insert(&*pending.back().instruction);
    return true;
  }

  return fail("unsupported branch target");
}

goto_programt::targett
asm_lowering_contextt::begin_conditional(const exprt &condition)
{
  note_reads(condition);
  ++conditional_depth;
  return body.add(
    goto_programt::make_incomplete_goto(not_exprt{condition}, location));
}

void asm_lowering_contextt::end_conditional(goto_programt::targett begin)
{
  PRECONDITION(conditional_depth > 0);
  --conditional_depth;
  begin->complete_goto(body.add(goto_programt::make_skip(location)));
}

bool asm_lowering_contextt::finish(goto_programt &dest)
{
  exit_label = body.add(goto_programt::make_skip(location));

  for(auto &branch : pending)
  {
    goto_programt::targett target;
    if(branch.numeric)
    {
      const auto &definitions = numeric_labels[branch.label];
      if(branch.definitions_before >= definitions.size())
        return fail("undefined label " + branch.label + "f");
      target = definitions[branch.definitions_before];
    }
    else
    {
      auto it = label_definitions.find(branch.label);
      if(it == label_definitions.end())
        return fail("undefined label " + branch.label);
      target = it->second;
    }
    if(!check_unknown_at_target(target, branch.unknown))
      return false;
    note_branch(branch.instruction_index, target);
    branch.instruction->complete_goto(target);
  }

  if(!check_operand_contract())
    return false;

  for(auto &branch : exit_branches)
    branch->complete_goto(exit_label);

  // GCC binds a register variable (`register long x asm("rax")`) used as a
  // register operand to its register. The operand storage does not model
  // that, so a write to a named register that is neither an operand nor
  // clobbered may be a write to such a variable, and is not modeled.
  std::set<std::string> bound;
  for(const auto &operand : operands.operands)
  {
    if(!operand.fixed_register.empty())
      bound.insert(operand.fixed_register);
  }
  for(const auto &clobber : operands.clobbers)
  {
    const std::string canonical = semantics.canonical_register(clobber);
    if(!canonical.empty())
      bound.insert(canonical);
  }
  for(const auto &reg : written_registers)
  {
    if(bound.count(reg) == 0)
    {
      return fail(
        "writes register " + reg +
        ", which is neither an operand nor clobbered (and may hold a register "
        "variable)");
    }
  }

  // Register and flag outputs are assigned after the instructions. Compilers
  // differ in whether they compute the address of such an output, if that
  // depends on the program state (as for `a[i]`), before the statement or
  // after writing the other outputs (GCC at -O0 computes it after), so the
  // statement is not interpreted if another output or a "memory" clobber may
  // change that address.
  if(operands.number_of_outputs > 1 || operands.clobbers_memory())
  {
    for(std::size_t i = 0; i < operands.number_of_outputs; ++i)
    {
      const asm_operandt &operand = operands.operands[i];
      if(
        (operand.kind == asm_operandt::kindt::REGISTER ||
         operand.kind == asm_operandt::kindt::FLAG_OUTPUT) &&
        asm_approximationt::has_state_dependent_address(operand.expr))
      {
        return fail(
          "the address of output operand " + std::to_string(i) +
          " depends on the program state, and compilers differ in whether "
          "they compute it before or after writing the other outputs");
      }
    }
  }

  for(std::size_t i = 0; i < operands.operands.size(); ++i)
  {
    const asm_operandt &operand = operands.operands[i];
    if(!operand.is_output)
      continue;

    if(operand.kind == asm_operandt::kindt::REGISTER)
    {
      epilogue.add(goto_programt::make_assignment(
        operand.expr, from_bits(storage.at(i), operand.expr.type()), location));
    }
    else if(operand.kind == asm_operandt::kindt::FLAG_OUTPUT)
    {
      const exprt value = semantics.condition(operand.flag_condition, *this);
      if(value.is_nil())
        return fail("unsupported flag output " + operand.flag_condition);
      epilogue.add(goto_programt::make_assignment(
        operand.expr,
        typecast_exprt::conditional_cast(value, operand.expr.type()),
        location));
    }
  }

  for(const auto &symbol : declared)
    dest.add(goto_programt::make_decl(symbol, location));

  dest.destructive_append(prologue);
  dest.destructive_append(body);
  dest.destructive_append(epilogue);

  for(const auto &symbol : declared)
    dest.add(goto_programt::make_dead(symbol, location));

  return true;
}
