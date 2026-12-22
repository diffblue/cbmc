/*******************************************************************\

Module: Footprint check for --evaluation-order-strict

Author: Iason Marmanis

\*******************************************************************/

/// \file
/// Footprint check for --evaluation-order-strict

#include "evaluation_order_strict.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/message.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/pointer_predicates.h>
#include <util/prefix.h>
#include <util/simplify_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/suffix.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/initialize_function.h>

#include <langapi/language_util.h>

#include <algorithm>
#include <cstdint>
#include <functional>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace
{

constexpr std::size_t mask_width = 64;

const irep_idt begin_marker = CPROVER_PREFIX "evaluation_order_begin";
const irep_idt node_marker = CPROVER_PREFIX "evaluation_order_node";
const irep_idt end_marker = CPROVER_PREFIX "evaluation_order_end";
const irep_idt access_function = CPROVER_PREFIX "evaluation_order_access";
const irep_idt pending_function = CPROVER_PREFIX "evaluation_order_pending";
const irep_idt result_variable = CPROVER_PREFIX "evaluation_order_result";

/// Returns true if \p lvalue designates (part of) a volatile object. Reading
/// such an object may change it (C11 5.1.2.3p2). The objects whose values
/// are used to compute the address of \p lvalue, such as a volatile pointer
/// that is dereferenced, are accessed separately.
bool is_volatile_object(const exprt &lvalue)
{
  if(lvalue.type().get_bool(ID_C_volatile))
    return true;
  else if(lvalue.id() == ID_member)
    return is_volatile_object(to_member_expr(lvalue).compound());
  else if(lvalue.id() == ID_index)
    return is_volatile_object(to_index_expr(lvalue).array());
  else if(
    lvalue.id() == ID_typecast || lvalue.id() == ID_complex_real ||
    lvalue.id() == ID_complex_imag)
  {
    return is_volatile_object(to_unary_expr(lvalue).op());
  }
  else if(
    lvalue.id() == ID_byte_extract_little_endian ||
    lvalue.id() == ID_byte_extract_big_endian)
  {
    return is_volatile_object(to_byte_extract_expr(lvalue).op());
  }
  else
    return false;
}

/// An access to memory: the object it accesses, and whether it may change
/// the object.
struct accesst
{
  /// The expression that performs the access, for the property description.
  exprt lvalue;
  /// Whether the access may change the object.
  bool is_write = false;
  /// The number of bytes accessed, or zero for an access to the whole object.
  mp_integer size = 0;

  /// For footprints in symex: the lvalue that symex resolves to the accessed
  /// object: \ref lvalue, or the variable or the target of a pointer that it
  /// is part of, for an access to the whole object.
  exprt resolved;
  /// For footprints in symex: whether a pointer may point to the accessed
  /// object; false for an access to a variable whose address is never taken.
  bool may_be_pointed_to = true;

  /// For the witness byte: the object number of the object.
  exprt object;
  /// For the witness byte: whether the access is to (a part of) the target
  /// of a pointer, whose address may thus be null.
  bool through_pointer = false;
  /// For the witness byte: the offset of the first byte accessed, or nil for
  /// an access to the whole object (also one whose size does not fit an
  /// offset).
  exprt offset;
  /// For the witness byte: the identifier of the variable, for scalar
  /// variables whose address is never taken, which have ghost variables of
  /// their own.
  std::optional<irep_idt> variable;
  /// For the witness byte: whether the variable is a local variable, which
  /// only the expressions of its own function instance can access.
  bool is_local = false;
};

/// The ghost state of a variable with static lifetime whose address is never
/// taken, for the innermost open nesting level (see level_statet).
struct variable_statet
{
  /// The evaluations of the current expression that have read and written
  /// the variable, as bit masks.
  symbol_exprt reads;
  symbol_exprt writes;
  /// Whether any access within the current expression, of any evaluation
  /// and at any deeper level, has read or written the variable.
  symbol_exprt any_read;
  symbol_exprt any_write;
  /// Whether a read or write of the variable within the current expression
  /// conflicts with an evaluation of an enclosing level.
  symbol_exprt outer_read_conflict;
  symbol_exprt outer_write_conflict;
};

/// The ghost state of a nesting level. The ghost state of the innermost open
/// level is kept in global variables; when an expression begins, the begin
/// marker saves the state of the enclosing level in local variables of its
/// function, which the end marker restores. As the markers of an expression
/// execute in the same function instance, symex keeps one copy of the saved
/// state per open expression, also through recursion, so the number of
/// levels is not limited.
struct level_statet
{
  /// The evaluations of the current expression that have read and written
  /// the witness byte, as bit masks.
  symbol_exprt witness_reads;
  symbol_exprt witness_writes;
  /// Whether any access within the current expression, of any evaluation
  /// and at any deeper level, has read or written the witness byte: the
  /// accesses that the evaluation of the enclosing level performs through
  /// it.
  symbol_exprt witness_any_read;
  symbol_exprt witness_any_write;
  /// Whether a read or write of the witness byte within the current
  /// expression conflicts with an evaluation of an enclosing level; fixed
  /// when the expression begins, as the evaluations of the enclosing levels
  /// do not change while it is open.
  symbol_exprt outer_read_conflict;
  symbol_exprt outer_write_conflict;
  /// Whether an evaluation of an enclosing level is unordered with others,
  /// so that ending the execution would leave them pending.
  symbol_exprt outer_pending;
  /// The evaluation that the current reads and writes are attributed to (0
  /// outside of all evaluations of this level).
  symbol_exprt read_tag;
  symbol_exprt write_tag;
  /// The evaluations that are not in conflict with the current reads and
  /// writes, respectively.
  symbol_exprt read_ordered;
  symbol_exprt write_ordered;
  /// The evaluations that the current one is unordered with.
  symbol_exprt unordered;
};

/// An expression with unordered evaluations that is open at the instruction
/// being instrumented, in the function being instrumented.
struct open_expressiont
{
  /// Whether its current evaluation is checked (see prune).
  bool checked = false;
  /// The prefix of the names of its local ghost variables.
  std::string prefix;
  /// The local variables that hold the state of the enclosing level while it
  /// is open, created at its begin marker.
  std::optional<level_statet> saved;
  /// The local variables that hold the state of the variables with static
  /// lifetime that it may access.
  std::map<irep_idt, variable_statet> saved_variables;
  /// For each local variable of the function that it accesses, the local
  /// variables that hold the evaluations that have read and written it.
  std::map<irep_idt, std::pair<symbol_exprt, symbol_exprt>> locals;
  /// The instruction after which the ghost variables of the local variables
  /// are declared.
  goto_programt::targett begin;
  /// The ghost variables declared at the begin marker, which end their
  /// lifetime at the end marker.
  std::vector<symbol_exprt> declared;
};

/// Returns true if \p instruction is an assumption that the check treats as
/// possibly ending the execution.
static bool is_checked_assumption(
  const goto_programt::instructiont &instruction,
  const namespacet &ns)
{
  if(!instruction.is_assume())
    return false;
  // Limitation of this prototype: the models of the built-in library use
  // assumptions to constrain their nondeterministic results, which only
  // ends executions that the model excludes, or follows an assertion of
  // the same condition (malloc); only their assumptions that always end
  // the execution (exit, abort) are checked, which is not confirmed to be
  // sound for each model (see evaluation_order_strict.h).
  const std::string &file = id2string(instruction.source_location().get_file());
  return !has_prefix(file, "<builtin-library") ||
         simplify_expr(instruction.condition(), ns).is_false();
}

/// The memory that code may access: the variables that it may read and
/// write directly, by identifier, and whether it may read or write memory
/// through pointers. Pointers are not resolved: the value sets of the
/// pointer analyses can miss targets (for instance after memcpy of
/// pointers, a store through a pointer whose target is not known, or a
/// store of a pointer at an offset into a struct), so an access through a
/// pointer may access any memory.
struct static_footprintt
{
  std::set<irep_idt> reads;
  std::set<irep_idt> writes;
  bool unknown_reads = false;
  bool unknown_writes = false;
  /// Set when the code contains an assumption that the check treats as
  /// possibly ending the execution.
  bool may_end = false;
  /// Set when the code calls a function that is not known.
  bool unknown_callee = false;

  /// Add the accesses and flags of \p other to this footprint.
  void add(const static_footprintt &other)
  {
    reads.insert(other.reads.begin(), other.reads.end());
    writes.insert(other.writes.begin(), other.writes.end());
    unknown_reads = unknown_reads || other.unknown_reads;
    unknown_writes = unknown_writes || other.unknown_writes;
    may_end = may_end || other.may_end;
    unknown_callee = unknown_callee || other.unknown_callee;
  }
};

/// Whether the sets \p a and \p b have an element in common.
static bool intersect(const std::set<irep_idt> &a, const std::set<irep_idt> &b)
{
  for(const auto &identifier : a)
  {
    if(b.count(identifier) != 0)
      return true;
  }
  return false;
}

/// Collects the static footprints of instructions. The footprints cover at
/// least the accesses that evaluation_order_instrumentert checks: objects
/// it does not track (see is_tracked) are left out, and so are local
/// variables whose address is never taken when \p skip_locals is set, as
/// each call of their function has its own instance.
class static_footprint_collectort
{
public:
  static_footprint_collectort(
    const namespacet &ns,
    std::function<bool(const symbol_exprt &)> is_tracked,
    const std::unordered_set<irep_idt> &address_taken)
    : ns(ns), is_tracked(std::move(is_tracked)), address_taken(address_taken)
  {
  }

  /// Add the accesses of \p instruction to \p _dest, except for those of
  /// the functions that it calls, which are added to \p callees.
  void add_instruction(
    const goto_programt::instructiont &instruction,
    bool _skip_locals,
    static_footprintt &_dest,
    std::set<irep_idt> &callees)
  {
    skip_locals = _skip_locals;
    dest = &_dest;

    if(instruction.is_assign())
    {
      add_read(instruction.assign_rhs());
      add_lvalue(instruction.assign_lhs(), true);
    }
    else if(instruction.is_function_call())
    {
      const exprt &called_function = instruction.call_function();
      const auto &arguments = instruction.call_arguments();
      for(const auto &argument : arguments)
        add_read(argument);
      if(called_function.id() != ID_symbol)
        dest->unknown_reads = dest->unknown_writes = dest->unknown_callee =
          true;
      else
      {
        const irep_idt &identifier =
          to_symbol_expr(called_function).get_identifier();
        if(identifier == CPROVER_PREFIX "deallocate" && arguments.size() == 1)
          add_pointees(arguments.front(), true);
        callees.insert(identifier);
      }
      if(instruction.call_lhs().is_not_nil())
        add_lvalue(instruction.call_lhs(), true);
    }
    else if(instruction.is_other())
    {
      const codet &code = instruction.get_other();
      const irep_idt &statement = code.get_statement();
      for(const auto &op : code.operands())
        add_read(op);
      if(
        (statement == ID_array_set || statement == ID_array_copy ||
         statement == ID_array_replace || statement == ID_havoc_object) &&
        !code.operands().empty())
      {
        add_pointees(code.op0(), true);
        if(statement != ID_array_set && code.operands().size() == 2)
          add_pointees(code.op1(), false);
      }
    }
    else if(
      instruction.is_goto() || instruction.is_assume() ||
      instruction.is_assert())
    {
      add_read(instruction.condition());
      if(is_checked_assumption(instruction, ns))
        dest->may_end = true;
    }
    else if(instruction.is_set_return_value())
      add_read(instruction.return_value());
    else if(
      instruction.is_start_thread() || instruction.is_end_thread() ||
      instruction.is_throw() || instruction.is_catch())
    {
      dest->unknown_reads = dest->unknown_writes = true;
    }

    dest = nullptr;
  }

private:
  const namespacet &ns;
  const std::function<bool(const symbol_exprt &)> is_tracked;
  const std::unordered_set<irep_idt> &address_taken;

  bool skip_locals = false;
  static_footprintt *dest = nullptr;

  /// Add a read, or a write if \p is_write, of the variable \p symbol_expr,
  /// if it is tracked (and, when locals are skipped, if it has static
  /// lifetime or its address is taken).
  void add_symbol(const symbol_exprt &symbol_expr, bool is_write)
  {
    if(symbol_expr.type().id() == ID_code || !is_tracked(symbol_expr))
      return;
    const irep_idt &identifier = symbol_expr.get_identifier();
    if(skip_locals && address_taken.count(identifier) == 0)
    {
      const symbolt *symbol = ns.get_symbol_table().lookup(identifier);
      if(symbol != nullptr && !symbol->is_static_lifetime)
        return;
    }
    (is_write ? dest->writes : dest->reads).insert(identifier);
  }

  /// Add an access to the memory that \p pointer points to.
  void add_pointees(const exprt &, bool is_write)
  {
    (is_write ? dest->unknown_writes : dest->unknown_reads) = true;
  }

  /// Add the access to the object that \p lvalue denotes, and the reads
  /// that computing its address performs.
  void add_lvalue(const exprt &lvalue, bool is_write)
  {
    if(lvalue.id() == ID_symbol)
      add_symbol(to_symbol_expr(lvalue), is_write);
    else if(lvalue.id() == ID_index)
    {
      add_lvalue(to_index_expr(lvalue).array(), is_write);
      add_read(to_index_expr(lvalue).index());
    }
    else if(lvalue.id() == ID_member)
      add_lvalue(to_member_expr(lvalue).compound(), is_write);
    else if(lvalue.id() == ID_dereference)
    {
      const exprt &pointer = to_dereference_expr(lvalue).pointer();
      add_read(pointer);
      add_pointees(pointer, is_write);
    }
    else if(
      lvalue.id() == ID_typecast || lvalue.id() == ID_complex_real ||
      lvalue.id() == ID_complex_imag)
    {
      add_lvalue(to_unary_expr(lvalue).op(), is_write);
    }
    else if(
      lvalue.id() == ID_byte_extract_little_endian ||
      lvalue.id() == ID_byte_extract_big_endian)
    {
      add_lvalue(to_byte_extract_expr(lvalue).op(), is_write);
      add_read(to_byte_extract_expr(lvalue).offset());
    }
    else if(lvalue.id() == ID_if)
    {
      add_read(to_if_expr(lvalue).cond());
      add_lvalue(to_if_expr(lvalue).true_case(), is_write);
      add_lvalue(to_if_expr(lvalue).false_case(), is_write);
    }
    else if(lvalue.is_constant() || lvalue.id() == ID_string_constant)
      return;
    else if(is_write)
      dest->unknown_reads = dest->unknown_writes = true;
    else
      add_read(lvalue);
  }

  /// Add the reads that computing the address of \p object performs.
  void add_address(const exprt &object)
  {
    if(object.id() == ID_index)
    {
      add_address(to_index_expr(object).array());
      add_read(to_index_expr(object).index());
    }
    else if(object.id() == ID_member)
      add_address(to_member_expr(object).compound());
    else if(object.id() == ID_dereference)
      add_read(to_dereference_expr(object).pointer());
    else if(object.id() == ID_typecast)
      add_address(to_typecast_expr(object).op());
    else if(
      object.id() == ID_byte_extract_little_endian ||
      object.id() == ID_byte_extract_big_endian)
    {
      add_address(to_byte_extract_expr(object).op());
      add_read(to_byte_extract_expr(object).offset());
    }
    else if(object.id() == ID_if)
    {
      add_read(to_if_expr(object).cond());
      add_address(to_if_expr(object).true_case());
      add_address(to_if_expr(object).false_case());
    }
    else if(
      object.id() != ID_symbol && !object.is_constant() &&
      object.id() != ID_string_constant && object.id() != ID_label)
    {
      add_read(object);
    }
  }

  /// Add the reads of memory that evaluating \p expr performs.
  void add_read(const exprt &expr)
  {
    if(expr.id() == ID_address_of)
      add_address(to_address_of_expr(expr).object());
    else if(
      expr.id() == ID_symbol || expr.id() == ID_dereference ||
      expr.id() == ID_index || expr.id() == ID_member)
    {
      add_lvalue(expr, is_volatile_object(expr));
    }
    else
    {
      for(const auto &op : expr.operands())
        add_read(op);
    }
  }
};

class evaluation_order_instrumentert
{
public:
  evaluation_order_instrumentert(
    goto_modelt &goto_model,
    evaluation_order_trackingt tracking,
    message_handlert &message_handler)
    : goto_model(goto_model),
      ns(goto_model.symbol_table),
      log(message_handler),
      tracking(tracking),
      mask_type(mask_width),
      witness_object(irep_idt{}, size_type()),
      witness_offset(irep_idt{}, unsignedbv_typet{offset_bits()}),
      depth(irep_idt{}, unsigned_int_type())
  {
  }

  /// Instrument the program, see instrument_evaluation_order_strict.
  void operator()();

private:
  goto_modelt &goto_model;
  namespacet ns;
  messaget log;
  /// Where the footprints of the evaluations are kept.
  const evaluation_order_trackingt tracking;

  /// Variables whose address is taken somewhere in the program; only these
  /// (and dynamically allocated objects) can be accessed through pointers.
  std::unordered_set<irep_idt> address_taken;
  /// Whether the instruction being instrumented is part of an expression
  /// with unordered evaluations in its own function.
  bool in_own_expression = false;

  bool is_marker(const goto_programt::instructiont &) const;
  bool is_marker(const goto_programt::instructiont &, const irep_idt &) const;
  bool is_checked_node(const goto_programt::instructiont &) const;
  void collect_address_taken();
  void prune();

  bool is_tracked_symbol(const symbol_exprt &) const;
  std::optional<exprt> whole_object(const exprt &lvalue) const;
  void add_access(
    const exprt &lvalue,
    bool is_write,
    std::vector<accesst> &accesses) const;
  void collect_reads(const exprt &, std::vector<accesst> &) const;
  void collect_address_reads(const exprt &, std::vector<accesst> &) const;
  void collect_pointer_access(
    const exprt &pointer,
    bool is_write,
    std::vector<accesst> &) const;
  void collect_accesses(
    const goto_programt::instructiont &,
    std::vector<accesst> &before,
    std::vector<accesst> &after) const;

  // Footprints in symex

  /// The function that symex interprets as the question whether an access
  /// conflicts with an evaluation unordered with the current one.
  symbol_exprt access_query{irep_idt{}, typet{}};
  /// The function that symex interprets as the question whether the current
  /// evaluation is unordered with others.
  symbol_exprt pending_query{irep_idt{}, typet{}};
  /// The variable that holds the answer of symex up to the assertion that
  /// follows.
  symbol_exprt result{irep_idt{}, bool_typet{}};

  symbol_exprt
  add_symbol(const irep_idt &identifier, const typet &type, bool is_variable);
  goto_programt query_accesses(
    const std::vector<accesst> &,
    const irep_idt &function_id,
    const source_locationt &) const;
  goto_programt
  query_assumption(const exprt &condition, const source_locationt &) const;
  void instrument_with_queries(
    const irep_idt &function_id,
    goto_programt &body,
    bool instrument_all);

  // The witness byte

  /// The type of the masks, as wide as the largest number of evaluations of
  /// one expression in the program.
  unsignedbv_typet mask_type;
  /// The witness byte: its object number and its offset, chosen
  /// nondeterministically before the program starts. The ghost state records
  /// the accesses to this byte only; as every byte is a possible choice, a
  /// conflict on any byte fails the check for some choice.
  symbol_exprt witness_object;
  symbol_exprt witness_offset;

  /// The number of bits of the offset in a pointer; offsets are compared
  /// modulo two to the power of this, as pointers store them.
  static std::size_t offset_bits()
  {
    return config.ansi_c.pointer_width - config.bv_encoding.object_bits;
  }

  exprt hits_witness(const accesst &) const;

  symbol_exprt depth;
  /// The state of the innermost open nesting level, in global variables;
  /// set once the width of the masks is known.
  std::optional<level_statet> current;
  /// The state of each tracked variable with static lifetime at the
  /// innermost open level.
  std::map<irep_idt, variable_statet> variable_states;
  /// The tracked variables with static lifetime that each expression with
  /// unordered evaluations (by its begin marker) may access, also in the
  /// functions it calls.
  std::unordered_map<const goto_programt::instructiont *, std::set<irep_idt>>
    expression_variables;
  /// All tracked variables with static lifetime that the program accesses,
  /// for expressions that call functions that are not known.
  std::set<irep_idt> all_variables;

  /// The expressions with unordered evaluations of the function being
  /// instrumented that are open at the instruction being instrumented,
  /// innermost last: the innermost nesting levels, the only ones at which
  /// its local variables can be accessed.
  std::vector<open_expressiont> open_expressions;
  /// The number of expressions with unordered evaluations instrumented so
  /// far, which names their local ghost variables.
  std::size_t expression_count = 0;

  symbol_exprt add_ghost(const std::string &name, const typet &type);
  symbol_exprt add_local(
    const irep_idt &function_id,
    const std::string &name,
    const typet &type);
  level_statet make_level_state(
    std::function<symbol_exprt(const std::string &, const typet &)>) const;
  variable_statet make_variable_state(
    std::function<symbol_exprt(const std::string &, const typet &)>) const;
  const variable_statet &state_of(const irep_idt &variable);
  const std::pair<symbol_exprt, symbol_exprt> &local_ghosts(
    open_expressiont &,
    const irep_idt &function_id,
    const irep_idt &variable,
    goto_programt &body);
  bool is_tracked_variable(const irep_idt &) const;

  goto_programt check_accesses(
    const std::vector<accesst> &,
    const irep_idt &function_id,
    goto_programt &body,
    const source_locationt &);
  goto_programt
  check_assumption(const exprt &condition, const source_locationt &) const;
  goto_programt begin_expression(
    const goto_programt::instructiont &,
    const irep_idt &function_id,
    open_expressiont &);
  goto_programt end_expression(open_expressiont &, const source_locationt &);
  goto_programt set_tags(const goto_programt::instructiont &) const;

  void instrument(
    const irep_idt &function_id,
    goto_programt &body,
    bool instrument_all);
};

/// Hide the instructions of the ghost code \p code in traces, as for code
/// marked `__CPROVER_HIDE`, except its assertions, which are the properties.
static void hide_in_traces(goto_programt &code)
{
  for(auto &instruction : code.instructions)
  {
    if(!instruction.is_assert())
      instruction.source_location_nonconst().set_hide();
  }
}

/// Emit "if(condition) { body }" into \p dest.
void emit_if(
  goto_programt &dest,
  const exprt &condition,
  goto_programt &&body,
  const source_locationt &source_location)
{
  if(body.instructions.empty())
    return;
  goto_programt skip;
  const auto skip_target = skip.add(goto_programt::make_skip(source_location));
  dest.add(goto_programt::make_goto(
    skip_target, boolean_negate(condition), source_location));
  dest.destructive_append(body);
  dest.destructive_append(skip);
}

/// Returns the symbol \p identifier of \p type, adding it to the symbol
/// table on first use: a variable if \p is_variable is set, else a function
/// without a body.
symbol_exprt evaluation_order_instrumentert::add_symbol(
  const irep_idt &identifier,
  const typet &type,
  bool is_variable)
{
  if(const symbolt *existing = goto_model.symbol_table.lookup(identifier))
    return existing->symbol_expr();

  symbolt symbol{identifier, type, ID_C};
  symbol.base_name = identifier;
  symbol.pretty_name = identifier;
  symbol.is_static_lifetime = is_variable;
  symbol.is_lvalue = is_variable;
  symbol.is_state_var = is_variable;
  // each thread has its own copy, which is not a shared variable for symex
  symbol.is_thread_local = is_variable;
  symbol.location.set_file("<built-in-additions>");
  goto_model.symbol_table.add(symbol);
  return symbol.symbol_expr();
}

/// The ghost variable `__CPROVER_evaluation_order_<name>` with static
/// lifetime, of \p type, added to the symbol table on first use.
symbol_exprt evaluation_order_instrumentert::add_ghost(
  const std::string &name,
  const typet &type)
{
  const irep_idt identifier = CPROVER_PREFIX "evaluation_order_" + name;
  if(const symbolt *existing = goto_model.symbol_table.lookup(identifier))
    return existing->symbol_expr();

  symbolt symbol{identifier, type, ID_C};
  symbol.base_name = identifier;
  symbol.pretty_name = identifier;
  symbol.is_static_lifetime = true;
  symbol.is_lvalue = true;
  symbol.is_state_var = true;
  symbol.location.set_file("<built-in-additions>");
  goto_model.symbol_table.add(symbol);
  return symbol.symbol_expr();
}

/// A local ghost variable of \p function_id, which has an instance of its
/// own in each call of the function.
symbol_exprt evaluation_order_instrumentert::add_local(
  const irep_idt &function_id,
  const std::string &name,
  const typet &type)
{
  const irep_idt identifier =
    CPROVER_PREFIX "evaluation_order_" + id2string(function_id) + "::" + name;
  symbolt symbol{identifier, type, ID_C};
  symbol.base_name = identifier;
  symbol.pretty_name = identifier;
  symbol.is_lvalue = true;
  symbol.is_thread_local = true;
  symbol.is_file_local = true;
  symbol.location.set_file("<built-in-additions>");
  goto_model.symbol_table.add(symbol);
  return symbol.symbol_expr();
}

/// The ghost state of a nesting level, with each component made by
/// \p make from its name and type (global or local variables).
level_statet evaluation_order_instrumentert::make_level_state(
  std::function<symbol_exprt(const std::string &, const typet &)> make) const
{
  return level_statet{
    make("witness_reads", mask_type),
    make("witness_writes", mask_type),
    make("witness_any_read", bool_typet{}),
    make("witness_any_write", bool_typet{}),
    make("outer_read_conflict", bool_typet{}),
    make("outer_write_conflict", bool_typet{}),
    make("outer_pending", bool_typet{}),
    make("read_tag", mask_type),
    make("write_tag", mask_type),
    make("read_ordered", mask_type),
    make("write_ordered", mask_type),
    make("unordered", mask_type)};
}

/// The ghost state of a variable whose address is never taken, with each
/// component made by \p make from its name and type.
variable_statet evaluation_order_instrumentert::make_variable_state(
  std::function<symbol_exprt(const std::string &, const typet &)> make) const
{
  return variable_statet{
    make("reads", mask_type),
    make("writes", mask_type),
    make("any_read", bool_typet{}),
    make("any_write", bool_typet{}),
    make("outer_read_conflict", bool_typet{}),
    make("outer_write_conflict", bool_typet{})};
}

/// The components of \p state, in a fixed order.
static std::vector<const symbol_exprt *> components(const level_statet &state)
{
  return {
    &state.witness_reads,
    &state.witness_writes,
    &state.witness_any_read,
    &state.witness_any_write,
    &state.outer_read_conflict,
    &state.outer_write_conflict,
    &state.outer_pending,
    &state.read_tag,
    &state.write_tag,
    &state.read_ordered,
    &state.write_ordered,
    &state.unordered};
}

/// The components of \p state, in a fixed order.
static std::vector<const symbol_exprt *>
components(const variable_statet &state)
{
  return {
    &state.reads,
    &state.writes,
    &state.any_read,
    &state.any_write,
    &state.outer_read_conflict,
    &state.outer_write_conflict};
}

/// The ghost state of the variable \p variable, created when it is first
/// needed.
const variable_statet &
evaluation_order_instrumentert::state_of(const irep_idt &variable)
{
  auto entry = variable_states.find(variable);
  if(entry != variable_states.end())
    return entry->second;

  return variable_states
    .emplace(
      variable,
      make_variable_state(
        [this, &variable](const std::string &name, const typet &type)
        { return add_ghost(name + "$" + id2string(variable), type); }))
    .first->second;
}

/// The ghost variables that hold the evaluations of \p expression that have
/// read and written the local variable \p variable, declared at its begin
/// marker when they are first needed.
const std::pair<symbol_exprt, symbol_exprt> &
evaluation_order_instrumentert::local_ghosts(
  open_expressiont &expression,
  const irep_idt &function_id,
  const irep_idt &variable,
  goto_programt &body)
{
  auto entry = expression.locals.find(variable);
  if(entry != expression.locals.end())
    return entry->second;

  const std::string prefix = expression.prefix + id2string(variable) + "$";
  const std::pair<symbol_exprt, symbol_exprt> ghosts{
    add_local(function_id, prefix + "reads", mask_type),
    add_local(function_id, prefix + "writes", mask_type)};
  source_locationt source_location = expression.begin->source_location();
  source_location.set_hide();
  for(const symbol_exprt *ghost : {&ghosts.first, &ghosts.second})
  {
    body.insert_after(
      expression.begin,
      goto_programt::make_assignment(
        *ghost, from_integer(0, mask_type), source_location));
    body.insert_after(
      expression.begin, goto_programt::make_decl(*ghost, source_location));
    expression.declared.push_back(*ghost);
  }
  return expression.locals.emplace(variable, ghosts).first->second;
}

/// Whether \p identifier is a variable with static lifetime whose accesses
/// are tracked in ghost variables of its own (see add_access).
bool evaluation_order_instrumentert::is_tracked_variable(
  const irep_idt &identifier) const
{
  if(address_taken.count(identifier) != 0)
    return false;
  const symbolt *symbol = goto_model.symbol_table.lookup(identifier);
  if(
    symbol == nullptr || !symbol->is_static_lifetime ||
    !is_tracked_symbol(symbol->symbol_expr()))
  {
    return false;
  }
  const irep_idt &type = symbol->type.id();
  return type != ID_struct_tag && type != ID_union_tag && type != ID_struct &&
         type != ID_union && type != ID_array && type != ID_code;
}

/// The variable whose storage \p object (the operand of an address_of)
/// is part of, if any.
static std::optional<irep_idt> root_variable(const exprt &object)
{
  if(object.id() == ID_symbol)
    return to_symbol_expr(object).get_identifier();
  else if(object.id() == ID_index)
    return root_variable(to_index_expr(object).array());
  else if(object.id() == ID_member)
    return root_variable(to_member_expr(object).compound());
  else if(
    object.id() == ID_byte_extract_little_endian ||
    object.id() == ID_byte_extract_big_endian)
  {
    return root_variable(to_byte_extract_expr(object).op());
  }
  else if(object.id() == ID_typecast)
    return root_variable(to_typecast_expr(object).op());
  else if(object.id() == ID_if)
    return {}; // both cases are visited as operands
  else
    return {};
}

/// Collect in \ref address_taken the variables whose address the program
/// takes, in its code or in initial values.
void evaluation_order_instrumentert::collect_address_taken()
{
  const auto visit = [this](const exprt &expr)
  {
    expr.visit_pre(
      [this](const exprt &e)
      {
        if(e.id() != ID_address_of)
          return;
        const exprt &object = to_address_of_expr(e).object();
        // an address of a branch of ?: takes the address of both
        std::vector<const exprt *> objects{&object};
        while(!objects.empty())
        {
          const exprt *o = objects.back();
          objects.pop_back();
          if(o->id() == ID_if)
          {
            objects.push_back(&to_if_expr(*o).true_case());
            objects.push_back(&to_if_expr(*o).false_case());
          }
          else if(const auto variable = root_variable(*o))
            address_taken.insert(*variable);
        }
      });
  };

  for(const auto &[function_id, function] :
      goto_model.goto_functions.function_map)
  {
    for(const auto &instruction : function.body.instructions)
      instruction.apply(visit);
  }
  // initial values of variables that symex may use directly
  for(const auto &entry : goto_model.symbol_table.symbols)
  {
    if(entry.second.value.is_not_nil())
      visit(entry.second.value);
  }
}

/// Whether \p instruction is a call of one of the markers that goto
/// conversion emits for --evaluation-order-strict.
bool evaluation_order_instrumentert::is_marker(
  const goto_programt::instructiont &instruction) const
{
  if(
    !instruction.is_function_call() ||
    instruction.call_function().id() != ID_symbol)
  {
    return false;
  }
  const irep_idt &identifier =
    to_symbol_expr(instruction.call_function()).get_identifier();
  return identifier == begin_marker || identifier == node_marker ||
         identifier == end_marker;
}

/// Whether \p instruction is a call of the marker \p marker.
bool evaluation_order_instrumentert::is_marker(
  const goto_programt::instructiont &instruction,
  const irep_idt &marker) const
{
  return is_marker(instruction) &&
         to_symbol_expr(instruction.call_function()).get_identifier() == marker;
}

/// Returns true if \p instruction is a node marker that attributes accesses
/// to an evaluation, i.e., that prune() has not disabled.
bool evaluation_order_instrumentert::is_checked_node(
  const goto_programt::instructiont &instruction) const
{
  if(!is_marker(instruction, node_marker))
    return false;
  const auto &arguments = instruction.call_arguments();
  PRECONDITION(arguments.size() == 5);
  return numeric_cast_v<mp_integer>(to_constant_expr(arguments[0])) != 0 ||
         numeric_cast_v<mp_integer>(to_constant_expr(arguments[2])) != 0;
}

/// Disable the checks that cannot fail by the static footprints of the
/// evaluations: those of an evaluation that conflicts with no evaluation
/// unordered with it (see static_footprint_collectort), and that does not
/// contain an assumption that may end the execution while evaluations
/// unordered with it are pending. Its node marker is changed to attribute
/// its accesses to no evaluation. If this holds for all evaluations of an
/// expression, the markers of the expression are removed.
void evaluation_order_instrumentert::prune()
{
  static_footprint_collectort collector{
    ns,
    [this](const symbol_exprt &symbol_expr)
    { return is_tracked_symbol(symbol_expr); },
    address_taken};

  auto &function_map = goto_model.goto_functions.function_map;

  // The footprint of each function without the functions it calls, and the
  // functions it calls.
  std::unordered_map<irep_idt, static_footprintt> local_footprints;
  std::unordered_map<irep_idt, std::set<irep_idt>> callees_of;
  const auto compute_local = [&](const irep_idt &function_id)
  {
    if(local_footprints.count(function_id) != 0)
      return;
    static_footprintt &footprint = local_footprints[function_id];
    std::set<irep_idt> &callees = callees_of[function_id];
    const auto entry = function_map.find(function_id);
    // Functions without a body only assign a nondeterministic result.
    if(entry == function_map.end() || !entry->second.body_available())
      return;
    const goto_programt &body = entry->second.body;
    for(auto it = body.instructions.begin(); it != body.instructions.end();
        ++it)
    {
      if(!is_marker(*it))
        collector.add_instruction(*it, true, footprint, callees);
    }
  };

  // The footprint of a function including all functions it may call.
  std::unordered_map<irep_idt, static_footprintt> summaries;
  const auto summary = [&](const irep_idt &root) -> const static_footprintt &
  {
    const auto entry = summaries.find(root);
    if(entry != summaries.end())
      return entry->second;
    static_footprintt result;
    std::vector<irep_idt> todo{root};
    std::set<irep_idt> seen{root};
    while(!todo.empty())
    {
      const irep_idt function_id = todo.back();
      todo.pop_back();
      compute_local(function_id);
      result.add(local_footprints.at(function_id));
      for(const auto &callee : callees_of.at(function_id))
      {
        if(seen.insert(callee).second)
          todo.push_back(callee);
      }
    }
    return summaries.emplace(root, std::move(result)).first->second;
  };

  // the witness byte saves the state of these variables (see
  // begin_expression)
  if(tracking == evaluation_order_trackingt::WITNESS)
  {
    for(const auto &[function_id, function] : function_map)
    {
      compute_local(function_id);
      const static_footprintt &footprint = local_footprints.at(function_id);
      for(const auto *identifiers : {&footprint.reads, &footprint.writes})
      {
        for(const auto &identifier : *identifiers)
        {
          if(is_tracked_variable(identifier))
            all_variables.insert(identifier);
        }
      }
    }
  }

  struct nodet
  {
    goto_programt::targett marker;
    std::uint64_t read_tag, read_ordered, write_tag, write_ordered, unordered;
    static_footprintt footprint;
  };
  struct regiont
  {
    std::vector<goto_programt::targett> markers;
    std::vector<nodet> nodes;
  };

  // Whether two sets of accesses may access the same memory, where unknown
  // stands for accesses through pointers, which may access any memory.
  const auto overlap = [](
                         const std::set<irep_idt> &a,
                         bool a_unknown,
                         const std::set<irep_idt> &b,
                         bool b_unknown)
  {
    return (a_unknown && (b_unknown || !b.empty())) ||
           (b_unknown && !a.empty()) || intersect(a, b);
  };
  const auto unordered = [](
                           std::uint64_t x,
                           std::uint64_t x_ordered,
                           std::uint64_t y,
                           std::uint64_t y_ordered)
  { return (x_ordered & y) == 0 && (y_ordered & x) == 0; };
  const auto conflict = [&](const nodet &a, const nodet &b)
  {
    const static_footprintt &fa = a.footprint, &fb = b.footprint;
    return (unordered(
              a.write_tag, a.write_ordered, b.read_tag, b.read_ordered) &&
            overlap(
              fa.writes, fa.unknown_writes, fb.reads, fb.unknown_reads)) ||
           (unordered(
              a.write_tag, a.write_ordered, b.write_tag, b.write_ordered) &&
            overlap(
              fa.writes, fa.unknown_writes, fb.writes, fb.unknown_writes)) ||
           (unordered(
              a.read_tag, a.read_ordered, b.write_tag, b.write_ordered) &&
            overlap(fa.reads, fa.unknown_reads, fb.writes, fb.unknown_writes));
  };

  std::size_t evaluations = 0, unchecked_evaluations = 0;
  std::size_t expressions_total = 0, unchecked_expressions = 0;

  for(auto &[function_id, function] : function_map)
  {
    if(!function.body_available())
      continue;

    std::vector<regiont> regions;
    // the regions whose markers enclose the current instruction
    std::vector<std::size_t> open;
    goto_programt &body = function.body;
    for(auto it = body.instructions.begin(); it != body.instructions.end();
        ++it)
    {
      if(is_marker(*it, begin_marker))
      {
        open.push_back(regions.size());
        regions.emplace_back();
        regions.back().markers.push_back(it);
        continue;
      }
      if(is_marker(*it))
      {
        if(open.empty())
          continue;
        regiont &region = regions[open.back()];
        region.markers.push_back(it);
        if(is_marker(*it, end_marker))
        {
          open.pop_back();
          continue;
        }
        const auto &arguments = it->call_arguments();
        PRECONDITION(arguments.size() == 5);
        const auto mask = [&arguments](std::size_t i) {
          return numeric_cast_v<std::uint64_t>(to_constant_expr(arguments[i]));
        };
        region.nodes.push_back(
          {it, mask(0), mask(1), mask(2), mask(3), mask(4), {}});
        continue;
      }
      if(open.empty())
        continue;

      static_footprintt footprint;
      std::set<irep_idt> callees;
      collector.add_instruction(*it, false, footprint, callees);
      for(const auto &callee : callees)
        footprint.add(summary(callee));
      // the instruction executes within the current evaluation of each
      // enclosing region
      for(const std::size_t r : open)
      {
        if(!regions[r].nodes.empty())
          regions[r].nodes.back().footprint.add(footprint);
      }
    }

    for(regiont &region : regions)
    {
      auto &nodes = region.nodes;
      std::vector<bool> checked(nodes.size(), false);
      for(std::size_t i = 0; i < nodes.size(); ++i)
      {
        if(nodes[i].footprint.may_end && nodes[i].unordered != 0)
          checked[i] = true;
        for(std::size_t j = i + 1; j < nodes.size(); ++j)
        {
          if(conflict(nodes[i], nodes[j]) || conflict(nodes[j], nodes[i]))
            checked[i] = checked[j] = true;
        }
      }

      ++expressions_total;
      evaluations += nodes.size();
      const std::size_t number_checked =
        std::count(checked.begin(), checked.end(), true);
      unchecked_evaluations += nodes.size() - number_checked;
      if(number_checked == 0)
      {
        ++unchecked_expressions;
        for(const auto &marker : region.markers)
          marker->turn_into_skip();
        continue;
      }
      if(tracking == evaluation_order_trackingt::WITNESS)
      {
        std::set<irep_idt> variables;
        bool unknown_callee = false;
        for(const auto &node : nodes)
        {
          unknown_callee = unknown_callee || node.footprint.unknown_callee;
          for(const auto *identifiers :
              {&node.footprint.reads, &node.footprint.writes})
          {
            for(const auto &identifier : *identifiers)
            {
              if(is_tracked_variable(identifier))
                variables.insert(identifier);
            }
          }
        }
        expression_variables.emplace(
          &*region.markers.front(),
          unknown_callee ? all_variables : std::move(variables));
      }

      for(std::size_t i = 0; i < nodes.size(); ++i)
      {
        if(checked[i])
          continue;
        auto &arguments = nodes[i].marker->call_arguments();
        for(const std::size_t a : {0, 2, 4})
          arguments[a] = from_integer(0, arguments[a].type());
      }
    }
  }

  log.status() << "Evaluation-order strict check: the static footprints of "
               << unchecked_evaluations << " of " << evaluations
               << " evaluation(s) conflict with no evaluation unordered with "
               << "them; " << unchecked_expressions << " of "
               << expressions_total << " expression(s) need no check"
               << messaget::eom;
}

/// Whether accesses to the variable \p symbol_expr are tracked: not
/// functions, the state of the CPROVER library, return values or
/// temporaries of goto conversion.
bool evaluation_order_instrumentert::is_tracked_symbol(
  const symbol_exprt &symbol_expr) const
{
  if(symbol_expr.type().id() == ID_code)
    return false;
  const irep_idt &identifier = symbol_expr.get_identifier();
  // Limitation of this prototype: the state of the CPROVER library is not
  // tracked, which misses conflicts through the rounding mode and the
  // bookkeeping of malloc (see evaluation_order_strict.h).
  if(
    has_prefix(id2string(identifier), CPROVER_PREFIX) ||
    has_suffix(id2string(identifier), "#return_value"))
  {
    return false;
  }
  const symbolt *symbol = goto_model.symbol_table.lookup(identifier);
  // temporaries introduced by goto conversion hold intermediate values of
  // one evaluation and are passed on in the order of evaluation
  return symbol == nullptr || !symbol->is_auxiliary;
}

/// The lvalue that denotes the whole object that \p lvalue is part of (a
/// variable, or the target of a pointer), if the object is tracked.
std::optional<exprt>
evaluation_order_instrumentert::whole_object(const exprt &lvalue) const
{
  if(lvalue.id() == ID_symbol)
  {
    if(!is_tracked_symbol(to_symbol_expr(lvalue)))
      return {};
    return lvalue;
  }
  else if(lvalue.id() == ID_dereference)
    return lvalue;
  else if(lvalue.id() == ID_index)
    return whole_object(to_index_expr(lvalue).array());
  else if(lvalue.id() == ID_member)
    return whole_object(to_member_expr(lvalue).compound());
  else if(
    lvalue.id() == ID_byte_extract_little_endian ||
    lvalue.id() == ID_byte_extract_big_endian)
  {
    return whole_object(to_byte_extract_expr(lvalue).op());
  }
  else if(lvalue.id() == ID_typecast)
    return whole_object(to_typecast_expr(lvalue).op());
  else
    return {};
}

/// The object number of the object that \p whole (a variable or the target
/// of a pointer, see whole_object) denotes.
static exprt object_number(const exprt &whole)
{
  if(whole.id() == ID_dereference)
    return pointer_object(to_dereference_expr(whole).pointer());
  return pointer_object(address_of_exprt{whole});
}

/// The variable that \p lvalue accesses directly, if any.
static const symbol_exprt *accessed_variable(const exprt &lvalue)
{
  if(lvalue.id() == ID_symbol)
    return &to_symbol_expr(lvalue);
  else if(lvalue.id() == ID_index)
    return accessed_variable(to_index_expr(lvalue).array());
  else if(lvalue.id() == ID_member)
    return accessed_variable(to_member_expr(lvalue).compound());
  else if(
    lvalue.id() == ID_byte_extract_little_endian ||
    lvalue.id() == ID_byte_extract_big_endian)
  {
    return accessed_variable(to_byte_extract_expr(lvalue).op());
  }
  else if(lvalue.id() == ID_typecast)
    return accessed_variable(to_typecast_expr(lvalue).op());
  else
    return nullptr;
}

/// Add to \p accesses the access to \p lvalue, a write if \p is_write
/// is set, unless the accessed object is not tracked.
void evaluation_order_instrumentert::add_access(
  const exprt &lvalue,
  bool is_write,
  std::vector<accesst> &accesses) const
{
  const auto whole = whole_object(lvalue);
  if(!whole.has_value())
    return;

  accesst access;
  access.lvalue = lvalue;
  access.is_write = is_write || is_volatile_object(lvalue);
  access.resolved = *whole;
  access.object = object_number(*whole);
  access.through_pointer = whole->id() == ID_dereference;
  access.offset = nil_exprt{};

  if(const symbol_exprt *symbol_expr = accessed_variable(lvalue))
  {
    const irep_idt &identifier = symbol_expr->get_identifier();
    if(address_taken.count(identifier) == 0)
    {
      access.may_be_pointed_to = false;
      const symbolt *symbol = goto_model.symbol_table.lookup(identifier);
      // A local variable whose address is never taken is only accessed by
      // its own function, so it can only be in conflict within the
      // expressions of that function.
      if(symbol != nullptr && !symbol->is_static_lifetime && !in_own_expression)
      {
        return;
      }
      // all accesses to a scalar variable whose address is never taken
      // access the whole variable
      const typet &type = symbol_expr->type();
      if(
        lvalue.id() == ID_symbol && type.id() != ID_struct_tag &&
        type.id() != ID_union_tag && type.id() != ID_struct &&
        type.id() != ID_union && type.id() != ID_array)
      {
        access.variable = identifier;
        access.is_local = symbol != nullptr && !symbol->is_static_lifetime;
      }
    }
  }

  // Adjacent bit-fields are one memory location (C11 3.14), and a byte
  // extract need not have an address: both are accesses to the whole
  // object, and so is an access whose size is not known.
  const bool is_bit_field_or_byte_extract = has_subexpr(
    lvalue,
    [](const exprt &e)
    {
      return e.type().id() == ID_c_bit_field ||
             e.id() == ID_byte_extract_little_endian ||
             e.id() == ID_byte_extract_big_endian;
    });
  const auto size = pointer_offset_size(lvalue.type(), ns);
  // an object of size zero (an empty struct) has no bytes to access
  if(!is_bit_field_or_byte_extract && size.has_value() && size->get() == 0)
    return;
  if(!is_bit_field_or_byte_extract && size.has_value() && size->get() > 0)
  {
    access.size = size->get();
    access.resolved = lvalue;
    // the witness byte compares offsets, which must fit the range
    if(!access.variable.has_value() && size->get() < power(2, offset_bits()))
      access.offset = pointer_offset(address_of_exprt{lvalue});
  }

  accesses.push_back(std::move(access));
}

/// Whether \p expr denotes an object in memory.
static bool is_lvalue_path(const exprt &expr)
{
  if(expr.id() == ID_symbol)
    return expr.type().id() != ID_code;
  else if(expr.id() == ID_dereference)
    return true;
  else if(expr.id() == ID_index)
    return is_lvalue_path(to_index_expr(expr).array());
  else if(expr.id() == ID_member)
    return is_lvalue_path(to_member_expr(expr).compound());
  else
    return false;
}

/// Add to \p accesses the reads of memory that evaluating \p expr
/// performs.
void evaluation_order_instrumentert::collect_reads(
  const exprt &expr,
  std::vector<accesst> &accesses) const
{
  if(expr.id() == ID_address_of)
  {
    collect_address_reads(to_address_of_expr(expr).object(), accesses);
    return;
  }

  if(is_lvalue_path(expr))
  {
    add_access(expr, false, accesses);
    collect_address_reads(expr, accesses);
    return;
  }

  for(const auto &op : expr.operands())
    collect_reads(op, accesses);
}

/// Collect the reads that computing the address of \p lvalue performs.
void evaluation_order_instrumentert::collect_address_reads(
  const exprt &lvalue,
  std::vector<accesst> &accesses) const
{
  if(lvalue.id() == ID_index)
  {
    collect_address_reads(to_index_expr(lvalue).array(), accesses);
    collect_reads(to_index_expr(lvalue).index(), accesses);
  }
  else if(lvalue.id() == ID_member)
    collect_address_reads(to_member_expr(lvalue).compound(), accesses);
  else if(lvalue.id() == ID_dereference)
    collect_reads(to_dereference_expr(lvalue).pointer(), accesses);
  else if(lvalue.id() == ID_typecast)
    collect_address_reads(to_typecast_expr(lvalue).op(), accesses);
  else if(
    lvalue.id() == ID_byte_extract_little_endian ||
    lvalue.id() == ID_byte_extract_big_endian)
  {
    collect_address_reads(to_byte_extract_expr(lvalue).op(), accesses);
    collect_reads(to_byte_extract_expr(lvalue).offset(), accesses);
  }
  else if(lvalue.id() != ID_symbol && !lvalue.is_constant())
    collect_reads(lvalue, accesses);
}

/// Collect an access to the object that \p pointer points to, as performed
/// by built-in operations such as array_set or deallocation.
void evaluation_order_instrumentert::collect_pointer_access(
  const exprt &pointer,
  bool is_write,
  std::vector<accesst> &accesses) const
{
  collect_reads(pointer, accesses);
  if(pointer.type().id() == ID_pointer)
  {
    accesst access;
    access.lvalue = dereference_exprt{pointer};
    access.is_write = is_write;
    access.resolved = access.lvalue;
    access.object = pointer_object(pointer);
    access.through_pointer = true;
    access.offset = nil_exprt{};
    accesses.push_back(std::move(access));
  }
}

/// Collect the accesses of \p instruction: into \p before those that
/// happen before it executes, into \p after the write of the result of a
/// function call, which happens once the call returns.
void evaluation_order_instrumentert::collect_accesses(
  const goto_programt::instructiont &instruction,
  std::vector<accesst> &before,
  std::vector<accesst> &after) const
{
  if(instruction.is_assign())
  {
    collect_reads(instruction.assign_rhs(), before);
    collect_address_reads(instruction.assign_lhs(), before);
    add_access(instruction.assign_lhs(), true, before);
  }
  else if(instruction.is_function_call())
  {
    const exprt &function = instruction.call_function();
    const auto &arguments = instruction.call_arguments();
    if(function.id() != ID_symbol)
      collect_reads(function, before);
    for(const auto &argument : arguments)
      collect_reads(argument, before);

    if(
      function.id() == ID_symbol &&
      to_symbol_expr(function).get_identifier() == CPROVER_PREFIX
        "deallocate" &&
      arguments.size() == 1)
    {
      // deallocation ends the lifetime of the object
      collect_pointer_access(arguments.front(), true, before);
    }

    const exprt &lhs = instruction.call_lhs();
    if(lhs.is_not_nil())
    {
      collect_address_reads(lhs, after);
      add_access(lhs, true, after);
    }
  }
  else if(instruction.is_other())
  {
    const codet &code = instruction.get_other();
    const irep_idt &statement = code.get_statement();
    if(
      (statement == ID_array_set || statement == ID_array_copy ||
       statement == ID_array_replace) &&
      code.operands().size() == 2)
    {
      collect_pointer_access(code.op0(), true, before);
      if(statement == ID_array_set)
        collect_reads(code.op1(), before);
      else
        collect_pointer_access(code.op1(), false, before);
    }
    else if(statement == ID_havoc_object && code.operands().size() == 1)
      collect_pointer_access(code.op0(), true, before);
    else
    {
      for(const auto &op : code.operands())
        collect_reads(op, before);
    }
  }
  else if(
    instruction.is_goto() || instruction.is_assume() || instruction.is_assert())
  {
    collect_reads(instruction.condition(), before);
  }
  else if(instruction.is_set_return_value())
    collect_reads(instruction.return_value(), before);
}

/// Whether \p access accesses the witness byte: an access to the whole
/// object accesses all of its bytes, an access to a range of bytes those
/// whose offset is within the range (offsets are subtracted modulo the
/// range of offsets and compared without sign, so that offsets before the
/// start of the range are not within it).
exprt evaluation_order_instrumentert::hits_witness(const accesst &access) const
{
  exprt::operandst conjuncts;
  conjuncts.push_back(equal_exprt{
    witness_object,
    typecast_exprt::conditional_cast(access.object, witness_object.type())});
  if(access.offset.is_not_nil())
  {
    const typet &offset_type = witness_offset.type();
    conjuncts.push_back(binary_relation_exprt{
      minus_exprt{
        witness_offset,
        typecast_exprt::conditional_cast(access.offset, offset_type)},
      ID_lt,
      from_integer(access.size, offset_type)});
  }
  // An access at the null address accesses no memory for the check: it is
  // undefined in every order, and --pointer-check reports it. This is the
  // address that symex resolves with footprints in symex, so both report the
  // same conflicts; a member at a nonzero offset of a null pointer is an
  // integer address, as in CBMC's pointer encoding. (Integer addresses are
  // offsets in the object of the null pointer, so the object number alone
  // does not tell them apart.)
  if(access.through_pointer)
  {
    const address_of_exprt address{access.resolved};
    conjuncts.push_back(notequal_exprt{
      address, null_pointer_exprt{to_pointer_type(address.type())}});
  }
  return conjunction(conjuncts);
}

/// Check that none of the \p accesses conflicts with an access of an
/// unordered evaluation at any nesting level, and record them.
///
/// An access to the witness byte or to a variable with static lifetime is
/// checked and recorded at the innermost open level only. Its conflicts at
/// the enclosing levels are known when the innermost expression begins (see
/// level_statet::outer_read_conflict), and it is recorded at the enclosing
/// level when the innermost expression ends, as an access of the evaluation
/// that contains the expression (see end_expression). A local variable is
/// checked and recorded at each level of an expression of its own function
/// instance, whose state is in local variables of that instance.
goto_programt evaluation_order_instrumentert::check_accesses(
  const std::vector<accesst> &accesses,
  const irep_idt &function_id,
  goto_programt &body,
  const source_locationt &source_location)
{
  goto_programt dest;
  const exprt zero = from_integer(0, mask_type);

  for(const auto &access : accesses)
  {
    exprt::operandst conjuncts;
    goto_programt updates;

    // whether the access conflicts with none of the accesses recorded in
    // reads and writes, of evaluations not ordered with it
    const auto no_conflict = [&](
                               const level_statet &level,
                               const exprt &reads,
                               const exprt &writes) -> exprt
    {
      const symbol_exprt &tag =
        access.is_write ? level.write_tag : level.read_tag;
      const symbol_exprt &ordered =
        access.is_write ? level.write_ordered : level.read_ordered;
      // a read conflicts with unordered writes, a write with all unordered
      // accesses
      const exprt others =
        access.is_write ? exprt{bitor_exprt{writes, reads}} : writes;
      return or_exprt{
        equal_exprt{tag, zero},
        equal_exprt{bitand_exprt{others, bitnot_exprt{ordered}}, zero}};
    };
    // record the access in the masks reads and writes, if condition holds
    const auto record = [&](
                          const level_statet &level,
                          const symbol_exprt &reads,
                          const symbol_exprt &writes,
                          const exprt &condition)
    {
      const symbol_exprt &tag =
        access.is_write ? level.write_tag : level.read_tag;
      const symbol_exprt &recorded = access.is_write ? writes : reads;
      updates.add(goto_programt::make_assignment(
        recorded,
        if_exprt{
          and_exprt{notequal_exprt{tag, zero}, condition},
          bitor_exprt{recorded, tag},
          recorded},
        source_location));
    };

    const level_statet &level = *current;
    if(!access.variable.has_value())
    {
      const exprt hit = hits_witness(access);
      conjuncts.push_back(or_exprt{
        not_exprt{hit},
        and_exprt{
          no_conflict(level, level.witness_reads, level.witness_writes),
          not_exprt{
            access.is_write ? level.outer_write_conflict
                            : level.outer_read_conflict}}});
      record(level, level.witness_reads, level.witness_writes, hit);
      const symbol_exprt &any =
        access.is_write ? level.witness_any_write : level.witness_any_read;
      updates.add(goto_programt::make_assignment(
        any, or_exprt{any, hit}, source_location));
    }
    else if(access.is_local)
    {
      // the levels of the expressions of the variable's own function
      // instance: the innermost one in global variables, each enclosing one
      // saved by the expression it encloses
      const std::size_t own_levels = open_expressions.size();
      for(std::size_t j = 0; j < own_levels; ++j)
      {
        open_expressiont &expression = open_expressions[own_levels - 1 - j];
        const level_statet &state =
          j == 0 ? level : *open_expressions[own_levels - j].saved;
        const auto &ghosts =
          local_ghosts(expression, function_id, *access.variable, body);
        conjuncts.push_back(no_conflict(state, ghosts.first, ghosts.second));
        record(state, ghosts.first, ghosts.second, true_exprt{});
      }
    }
    else
    {
      const variable_statet &state = state_of(*access.variable);
      conjuncts.push_back(and_exprt{
        no_conflict(level, state.reads, state.writes),
        not_exprt{
          access.is_write ? state.outer_write_conflict
                          : state.outer_read_conflict}});
      record(level, state.reads, state.writes, true_exprt{});
      updates.add(goto_programt::make_assignment(
        access.is_write ? state.any_write : state.any_read,
        true_exprt{},
        source_location));
    }

    source_locationt annotated_location = source_location;
    annotated_location.set_property_class("evaluation-order");
    annotated_location.set_comment(
      std::string{access.is_write ? "write of " : "read of "} +
      from_expr(ns, function_id, access.lvalue) +
      " does not conflict with an evaluation unordered with it");
    dest.add(goto_programt::make_assertion(
      conjunction(conjuncts), annotated_location));
    dest.destructive_append(updates);
  }

  return dest;
}

/// Check that the assumption \p condition does not end the execution while
/// evaluations are pending that are unordered with the current one, at the
/// innermost level or at an enclosing one.
goto_programt evaluation_order_instrumentert::check_assumption(
  const exprt &condition,
  const source_locationt &source_location) const
{
  const exprt zero = from_integer(0, mask_type);
  const exprt none_pending = and_exprt{
    equal_exprt{current->unordered, zero}, not_exprt{current->outer_pending}};

  source_locationt annotated_location = source_location;
  annotated_location.set_property_class("evaluation-order");
  annotated_location.set_comment(
    "execution does not end within an evaluation that is unordered with "
    "others");
  goto_programt dest;
  dest.add(goto_programt::make_assertion(
    or_exprt{condition, none_pending}, annotated_location));
  return dest;
}

/// Whether an access with tag \p tag and ordered with \p ordered conflicts
/// with an access recorded in \p others.
static exprt
conflicts(const exprt &tag, const exprt &ordered, const exprt &others)
{
  const exprt zero = from_integer(0, tag.type());
  return and_exprt{
    notequal_exprt{tag, zero},
    notequal_exprt{bitand_exprt{others, bitnot_exprt{ordered}}, zero}};
}

/// The ghost code that replaces the begin marker \p instruction of
/// \p function_id: save the state of the enclosing level in \p expression,
/// and start the state of the new innermost level.
goto_programt evaluation_order_instrumentert::begin_expression(
  const goto_programt::instructiont &instruction,
  const irep_idt &function_id,
  open_expressiont &expression)
{
  const source_locationt &source_location = instruction.source_location();
  const exprt zero = from_integer(0, mask_type);
  goto_programt dest;
  const auto set = [&](const symbol_exprt &ghost, exprt value)
  {
    dest.add(
      goto_programt::make_assignment(ghost, std::move(value), source_location));
  };

  expression.prefix = std::to_string(expression_count++) + "::";
  const auto make_local = [&](const std::string &name, const typet &type)
  { return add_local(function_id, expression.prefix + name, type); };
  const auto save = [&](const symbol_exprt &saved, const symbol_exprt &ghost)
  {
    dest.add(goto_programt::make_decl(saved, source_location));
    set(saved, ghost);
    expression.declared.push_back(saved);
  };

  expression.saved = make_level_state(make_local);
  const level_statet &saved = *expression.saved;
  const level_statet &level = *current;
  {
    const auto saved_components = components(saved);
    const auto level_components = components(level);
    for(std::size_t c = 0; c < saved_components.size(); ++c)
      save(*saved_components[c], *level_components[c]);
  }

  // the variables with static lifetime that the expression may access
  const auto entry = expression_variables.find(&instruction);
  const std::set<irep_idt> &variables =
    entry != expression_variables.end() ? entry->second : all_variables;
  for(const irep_idt &variable : variables)
  {
    const variable_statet &state = state_of(variable);
    const variable_statet saved_state = make_variable_state(
      [&](const std::string &name, const typet &type)
      { return make_local(id2string(variable) + "$" + name, type); });
    const auto saved_components = components(saved_state);
    const auto state_components = components(state);
    for(std::size_t c = 0; c < saved_components.size(); ++c)
      save(*saved_components[c], *state_components[c]);
    expression.saved_variables.emplace(variable, saved_state);
  }

  set(depth, plus_exprt{depth, from_integer(1, depth.type())});

  // a read or write within the expression conflicts with the evaluation of
  // the enclosing level that contains the expression, or with one of a
  // level around it
  set(
    level.outer_read_conflict,
    or_exprt{
      saved.outer_read_conflict,
      conflicts(saved.read_tag, saved.read_ordered, saved.witness_writes)});
  set(
    level.outer_write_conflict,
    or_exprt{
      saved.outer_write_conflict,
      conflicts(
        saved.write_tag,
        saved.write_ordered,
        bitor_exprt{saved.witness_writes, saved.witness_reads})});
  set(
    level.outer_pending,
    or_exprt{saved.outer_pending, notequal_exprt{saved.unordered, zero}});
  set(level.witness_reads, zero);
  set(level.witness_writes, zero);
  set(level.witness_any_read, false_exprt{});
  set(level.witness_any_write, false_exprt{});
  for(const symbol_exprt *tag :
      {&level.read_tag,
       &level.write_tag,
       &level.read_ordered,
       &level.write_ordered,
       &level.unordered})
  {
    set(*tag, zero);
  }

  for(const auto &[variable, saved_state] : expression.saved_variables)
  {
    const variable_statet &state = variable_states.at(variable);
    set(
      state.outer_read_conflict,
      or_exprt{
        saved_state.outer_read_conflict,
        conflicts(saved.read_tag, saved.read_ordered, saved_state.writes)});
    set(
      state.outer_write_conflict,
      or_exprt{
        saved_state.outer_write_conflict,
        conflicts(
          saved.write_tag,
          saved.write_ordered,
          bitor_exprt{saved_state.writes, saved_state.reads})});
    set(state.reads, zero);
    set(state.writes, zero);
    set(state.any_read, false_exprt{});
    set(state.any_write, false_exprt{});
  }

  return dest;
}

/// The ghost code that replaces the end marker of \p expression: record its
/// accesses as accesses of the evaluation of the enclosing level that
/// contains it, and restore the state of the enclosing level.
goto_programt evaluation_order_instrumentert::end_expression(
  open_expressiont &expression,
  const source_locationt &source_location)
{
  const exprt zero = from_integer(0, mask_type);
  goto_programt dest;
  const auto set = [&](const symbol_exprt &ghost, exprt value)
  {
    dest.add(
      goto_programt::make_assignment(ghost, std::move(value), source_location));
  };
  const level_statet &saved = *expression.saved;
  const level_statet &level = *current;

  // the masks first, which read whether the expression accessed the memory
  const auto fold = [&](
                      const symbol_exprt &recorded,
                      const symbol_exprt &saved_recorded,
                      const symbol_exprt &any,
                      const symbol_exprt &tag)
  { set(recorded, bitor_exprt{saved_recorded, if_exprt{any, tag, zero}}); };
  fold(
    level.witness_reads,
    saved.witness_reads,
    level.witness_any_read,
    saved.read_tag);
  fold(
    level.witness_writes,
    saved.witness_writes,
    level.witness_any_write,
    saved.write_tag);
  set(
    level.witness_any_read,
    or_exprt{saved.witness_any_read, level.witness_any_read});
  set(
    level.witness_any_write,
    or_exprt{saved.witness_any_write, level.witness_any_write});
  for(const symbol_exprt *component :
      {&level.outer_read_conflict,
       &level.outer_write_conflict,
       &level.outer_pending,
       &level.read_tag,
       &level.write_tag,
       &level.read_ordered,
       &level.write_ordered,
       &level.unordered})
  {
    const auto level_components = components(level);
    const auto saved_components = components(saved);
    const std::size_t c =
      std::find(level_components.begin(), level_components.end(), component) -
      level_components.begin();
    set(*component, *saved_components[c]);
  }

  for(const auto &[variable, saved_state] : expression.saved_variables)
  {
    const variable_statet &state = variable_states.at(variable);
    fold(state.reads, saved_state.reads, state.any_read, saved.read_tag);
    fold(state.writes, saved_state.writes, state.any_write, saved.write_tag);
    set(state.any_read, or_exprt{saved_state.any_read, state.any_read});
    set(state.any_write, or_exprt{saved_state.any_write, state.any_write});
    set(state.outer_read_conflict, saved_state.outer_read_conflict);
    set(state.outer_write_conflict, saved_state.outer_write_conflict);
  }

  for(const symbol_exprt &ghost : expression.declared)
    dest.add(goto_programt::make_dead(ghost, source_location));

  set(depth, minus_exprt{depth, from_integer(1, depth.type())});
  return dest;
}

/// The ghost code that replaces the node marker \p instruction.
goto_programt evaluation_order_instrumentert::set_tags(
  const goto_programt::instructiont &instruction) const
{
  const auto &arguments = instruction.call_arguments();
  PRECONDITION(arguments.size() == 5);
  const auto narrow = [this](const exprt &mask)
  { return typecast_exprt::conditional_cast(mask, mask_type); };
  goto_programt dest;
  const level_statet &level = *current;
  const symbol_exprt *tags[] = {
    &level.read_tag,
    &level.read_ordered,
    &level.write_tag,
    &level.write_ordered,
    &level.unordered};
  for(std::size_t a = 0; a < 5; ++a)
  {
    dest.add(goto_programt::make_assignment(
      *tags[a], narrow(arguments[a]), instruction.source_location()));
  }
  return dest;
}

/// Instrument \p body of \p function_id: expand the markers, and check the
/// accesses and assumptions of all instructions if \p instrument_all is set,
/// otherwise only those between markers.
void evaluation_order_instrumentert::instrument(
  const irep_idt &function_id,
  goto_programt &body,
  bool instrument_all)
{
  open_expressions.clear();

  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    if(is_marker(*it))
    {
      goto_programt code;
      const bool is_begin = is_marker(*it, begin_marker);
      if(is_begin)
      {
        open_expressions.emplace_back();
        code = begin_expression(*it, function_id, open_expressions.back());
      }
      else if(is_marker(*it, end_marker))
      {
        INVARIANT(
          !open_expressions.empty(), "end marker matches a begin marker");
        code = end_expression(open_expressions.back(), it->source_location());
        open_expressions.pop_back();
      }
      else
      {
        INVARIANT(
          !open_expressions.empty(), "node marker is within an expression");
        open_expressions.back().checked = is_checked_node(*it);
        code = set_tags(*it);
      }

      hide_in_traces(code);
      const std::size_t size = code.instructions.size();
      body.insert_before_swap(it, code);
      std::advance(it, size);
      it->turn_into_skip();
      if(is_begin)
        open_expressions.back().begin = it;
      continue;
    }

    const bool in_checked_evaluation = std::any_of(
      open_expressions.begin(),
      open_expressions.end(),
      [](const open_expressiont &expression) { return expression.checked; });
    if(!instrument_all && !in_checked_evaluation)
      continue;

    in_own_expression = !open_expressions.empty();
    std::vector<accesst> before, after;
    collect_accesses(*it, before, after);

    const source_locationt &source_location = it->source_location();
    goto_programt checks =
      check_accesses(before, function_id, body, source_location);
    if(is_checked_assumption(*it, ns))
    {
      goto_programt assumption_check =
        check_assumption(it->condition(), source_location);
      checks.destructive_append(assumption_check);
    }

    const exprt in_evaluation =
      notequal_exprt{depth, from_integer(0, depth.type())};

    // the write of the result of a call happens once the call returns
    std::size_t after_size = 0;
    if(!after.empty())
    {
      goto_programt guarded;
      emit_if(
        guarded,
        in_evaluation,
        check_accesses(after, function_id, body, source_location),
        source_location);
      hide_in_traces(guarded);
      after_size = guarded.instructions.size();
      body.destructive_insert(std::next(it), guarded);
    }

    if(!checks.instructions.empty())
    {
      goto_programt guarded;
      emit_if(guarded, in_evaluation, std::move(checks), source_location);
      hide_in_traces(guarded);
      const std::size_t size = guarded.instructions.size();
      body.insert_before_swap(it, guarded);
      std::advance(it, size);
    }

    // skip the instrumentation of the result of a call
    std::advance(it, after_size);
  }
}

/// Footprints in symex: ask symex, for each of the \p accesses, whether it
/// conflicts with an access of an unordered evaluation of any of the
/// expressions that are being evaluated, and assert that it does not. Symex
/// records the access.
goto_programt evaluation_order_instrumentert::query_accesses(
  const std::vector<accesst> &accesses,
  const irep_idt &function_id,
  const source_locationt &source_location) const
{
  goto_programt dest;

  for(const auto &access : accesses)
  {
    dest.add(goto_programt::make_function_call(
      result,
      access_query,
      {access.resolved,
       from_integer(access.size, size_type()),
       make_boolean_expr(access.is_write),
       make_boolean_expr(access.may_be_pointed_to)},
      source_location));

    source_locationt annotated_location = source_location;
    annotated_location.set_property_class("evaluation-order");
    annotated_location.set_comment(
      std::string{access.is_write ? "write of " : "read of "} +
      from_expr(ns, function_id, access.lvalue) +
      " does not conflict with an evaluation unordered with it");
    dest.add(goto_programt::make_assertion(result, annotated_location));
  }

  return dest;
}

/// Footprints in symex: check that the assumption \p condition does not end
/// the execution while evaluations are pending that are unordered with the
/// current one.
goto_programt evaluation_order_instrumentert::query_assumption(
  const exprt &condition,
  const source_locationt &source_location) const
{
  goto_programt dest;
  dest.add(goto_programt::make_function_call(
    result, pending_query, {}, source_location));

  source_locationt annotated_location = source_location;
  annotated_location.set_property_class("evaluation-order");
  annotated_location.set_comment(
    "execution does not end within an evaluation that is unordered with "
    "others");
  dest.add(goto_programt::make_assertion(
    or_exprt{condition, not_exprt{result}}, annotated_location));
  return dest;
}

/// Footprints in symex: instrument \p body of \p function_id with the
/// queries, for the accesses and assumptions of all instructions if
/// \p instrument_all is set, otherwise only of those within evaluations that
/// are checked (see prune). The markers remain, for symex to interpret.
void evaluation_order_instrumentert::instrument_with_queries(
  const irep_idt &function_id,
  goto_programt &body,
  bool instrument_all)
{
  // For each enclosing expression with unordered evaluations, whether its
  // current evaluation is checked (see prune).
  std::vector<bool> open_regions;

  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    if(is_marker(*it))
    {
      if(is_marker(*it, begin_marker))
        open_regions.push_back(false);
      else if(is_marker(*it, end_marker))
      {
        if(!open_regions.empty())
          open_regions.pop_back();
      }
      else if(!open_regions.empty())
        open_regions.back() = is_checked_node(*it);
      continue;
    }

    const bool in_checked_evaluation =
      std::find(open_regions.begin(), open_regions.end(), true) !=
      open_regions.end();
    if(!instrument_all && !in_checked_evaluation)
      continue;

    in_own_expression = !open_regions.empty();
    std::vector<accesst> before, after;
    collect_accesses(*it, before, after);

    const source_locationt source_location = it->source_location();
    goto_programt checks = query_accesses(before, function_id, source_location);
    if(is_checked_assumption(*it, ns))
    {
      goto_programt assumption_check =
        query_assumption(it->condition(), source_location);
      checks.destructive_append(assumption_check);
    }

    // the write of the result of a call happens once the call returns
    std::size_t after_size = 0;
    if(!after.empty())
    {
      goto_programt after_checks =
        query_accesses(after, function_id, source_location);
      hide_in_traces(after_checks);
      after_size = after_checks.instructions.size();
      body.destructive_insert(std::next(it), after_checks);
    }

    if(!checks.instructions.empty())
    {
      hide_in_traces(checks);
      const std::size_t size = checks.instructions.size();
      body.insert_before_swap(it, checks);
      std::advance(it, size);
    }

    // skip the instrumentation of the result of a call
    std::advance(it, after_size);
  }
}

/// Instrument the program, see instrument_evaluation_order_strict.
void evaluation_order_instrumentert::operator()()
{
  auto &function_map = goto_model.goto_functions.function_map;

  const auto has_markers = [this](const goto_functionst::goto_functiont &f)
  {
    return std::any_of(
      f.body.instructions.begin(),
      f.body.instructions.end(),
      [this](const goto_programt::instructiont &instruction)
      { return is_marker(instruction); });
  };
  if(std::none_of(
       function_map.begin(),
       function_map.end(),
       [&has_markers](const auto &entry) { return has_markers(entry.second); }))
  {
    return;
  }

  collect_address_taken();
  prune();

  // The functions with markers, and the functions called within checked
  // evaluations.
  std::set<irep_idt> with_markers, called;
  for(const auto &[function_id, function] : function_map)
  {
    std::vector<bool> open_regions;
    for(const auto &instruction : function.body.instructions)
    {
      if(is_marker(instruction))
      {
        with_markers.insert(function_id);
        if(is_marker(instruction, begin_marker))
          open_regions.push_back(false);
        else if(is_marker(instruction, end_marker))
        {
          if(!open_regions.empty())
            open_regions.pop_back();
        }
        else if(!open_regions.empty())
          open_regions.back() = is_checked_node(instruction);
      }
      else if(
        std::find(open_regions.begin(), open_regions.end(), true) !=
          open_regions.end() &&
        instruction.is_function_call() &&
        instruction.call_function().id() == ID_symbol)
      {
        called.insert(
          to_symbol_expr(instruction.call_function()).get_identifier());
      }
    }
  }

  if(with_markers.empty())
  {
    goto_model.goto_functions.update();
    return;
  }

  // Everything that the called functions call may execute within an
  // evaluation as well.
  std::vector<irep_idt> worklist(called.begin(), called.end());
  while(!worklist.empty())
  {
    const irep_idt function_id = worklist.back();
    worklist.pop_back();
    const auto entry = function_map.find(function_id);
    if(entry == function_map.end())
      continue;
    for(const auto &instruction : entry->second.body.instructions)
    {
      if(
        instruction.is_function_call() &&
        instruction.call_function().id() == ID_symbol)
      {
        const irep_idt &callee =
          to_symbol_expr(instruction.call_function()).get_identifier();
        if(called.insert(callee).second)
          worklist.push_back(callee);
      }
    }
  }

  log.status() << "Evaluation-order strict check: " << with_markers.size()
               << " function(s) with unordered evaluations, " << called.size()
               << " function(s) called within them" << messaget::eom;

  if(tracking == evaluation_order_trackingt::SYMEX)
  {
    code_typet access_type{{}, bool_typet{}};
    access_type.make_ellipsis();
    access_query = add_symbol(access_function, access_type, false);
    pending_query =
      add_symbol(pending_function, code_typet{{}, bool_typet{}}, false);
    result = add_symbol(result_variable, bool_typet{}, true);

    for(auto &[function_id, function] : function_map)
    {
      if(!function.body_available())
        continue;
      const bool instrument_all = called.count(function_id) != 0;
      if(instrument_all || with_markers.count(function_id) != 0)
        instrument_with_queries(function_id, function.body, instrument_all);
    }

    // The markers and the queries remain in the program as calls of
    // functions without a body, which symex interprets; like all functions,
    // they need an entry in the function map (a goto binary has none for the
    // markers).
    for(const irep_idt &identifier :
        {begin_marker,
         node_marker,
         end_marker,
         access_function,
         pending_function})
    {
      function_map.emplace(identifier, goto_functionst::goto_functiont{});
    }

    goto_model.goto_functions.update();
    return;
  }

  // The masks need one bit per evaluation of the largest expression.
  std::size_t width = 1;
  for(const auto &[function_id, function] : function_map)
  {
    for(const auto &instruction : function.body.instructions)
    {
      if(
        !is_marker(instruction) ||
        to_symbol_expr(instruction.call_function()).get_identifier() !=
          node_marker)
      {
        continue;
      }
      for(const auto &argument : instruction.call_arguments())
      {
        const auto value = numeric_cast<mp_integer>(argument);
        CHECK_RETURN(value.has_value());
        width = std::max(width, address_bits(*value + 1));
      }
    }
  }
  mask_type = unsignedbv_typet{width};

  witness_object = add_ghost("witness_object", size_type());
  witness_offset = add_ghost("witness_offset", unsignedbv_typet{offset_bits()});
  depth = add_ghost("depth", unsigned_int_type());
  current = make_level_state([this](const std::string &name, const typet &type)
                             { return add_ghost(name, type); });

  for(auto &[function_id, function] : function_map)
  {
    if(!function.body_available())
      continue;
    const bool instrument_all = called.count(function_id) != 0;
    if(instrument_all || with_markers.count(function_id) != 0)
      instrument(function_id, function.body, instrument_all);
  }

  // Initialise the witness and the ghost state before anything else executes.
  const auto initialize = function_map.find(INITIALIZE_FUNCTION);
  if(initialize != function_map.end() && initialize->second.body_available())
  {
    goto_programt &init_body = initialize->second.body;
    const source_locationt &source_location =
      init_body.instructions.front().source_location();
    goto_programt init;
    // Any byte may be the witness. As for __CPROVER_dead_object, the choice
    // is made in the hidden initialisation function: plain-text traces do not
    // show it, JSON and XML traces do.
    init.add(goto_programt::make_assignment(
      witness_object,
      side_effect_expr_nondett{witness_object.type(), source_location},
      source_location));
    init.add(goto_programt::make_assignment(
      witness_offset,
      side_effect_expr_nondett{witness_offset.type(), source_location},
      source_location));
    init.add(goto_programt::make_assignment(
      depth, from_integer(0, depth.type()), source_location));
    // no expression is open: nothing is recorded, nothing is pending
    const auto zero = [&](const symbol_exprt &ghost)
    {
      init.add(goto_programt::make_assignment(
        ghost,
        ghost.type().id() == ID_bool ? exprt{false_exprt{}}
                                     : from_integer(0, ghost.type()),
        source_location));
    };
    for(const symbol_exprt *ghost : components(*current))
      zero(*ghost);
    for(const auto &entry : variable_states)
    {
      for(const symbol_exprt *ghost : components(entry.second))
        zero(*ghost);
    }
    init_body.insert_before_swap(init_body.instructions.begin(), init);
  }
  else
  {
    log.warning() << "Evaluation-order strict check: no " << INITIALIZE_FUNCTION
                  << " function, the nesting depth is not initialised"
                  << messaget::eom;
  }

  goto_model.goto_functions.update();
}
} // namespace

void instrument_evaluation_order_strict(
  goto_modelt &goto_model,
  evaluation_order_trackingt tracking,
  message_handlert &message_handler)
{
  evaluation_order_instrumentert{goto_model, tracking, message_handler}();
}
