/*******************************************************************\

Module: Dynamic frame condition checking

Author: Felipe R. Monteiro, felisous@amazon.com

\*******************************************************************/

#include "dfcc_write_summaries.h"

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/expr_util.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol.h>

#include <goto-programs/goto_functions.h>

#include "dfcc_is_cprover_symbol.h"

#include <functional>
#include <optional>

/// \p type, or the type its tag names.
static const typet &follow_tags(const typet &type, const namespacet &ns)
{
  if(type.id() == ID_struct_tag)
    return ns.follow_tag(to_struct_tag_type(type));
  if(type.id() == ID_union_tag)
    return ns.follow_tag(to_union_tag_type(type));
  if(type.id() == ID_c_enum_tag)
    return ns.follow_tag(to_c_enum_tag_type(type));
  return type;
}

/// Whether \p type is a union, or a tag that names one.
static bool is_union(const typet &type)
{
  return type.id() == ID_union || type.id() == ID_union_tag;
}

/// The type of the elements of \p type, if it is an array, recursively.
static const typet &element_type(const typet &type)
{
  if(type.id() == ID_array || type.id() == ID_vector)
    return element_type(to_type_with_subtype(type).subtype());
  return type;
}

/// The origins of a pointer that may point anywhere.
static dfcc_originst make_unknown()
{
  dfcc_originst result;
  result.unknown = true;
  return result;
}

/// \p origins, with the position in each local that they point to replaced
/// by \p position of the local and that position.
static dfcc_originst with_positions(
  dfcc_originst origins,
  const std::function<typet(const irep_idt &, const typet &)> &position)
{
  std::set<std::pair<irep_idt, typet>> locals;
  for(const auto &local : origins.locals)
    locals.emplace(local.first, position(local.first, local.second));
  origins.locals = std::move(locals);
  return origins;
}

/// The object that the lvalue \p lhs is a part of, if it is a member, element,
/// byte extract or type cast of an object, or null.
static const exprt *part_of(const exprt &lhs)
{
  if(
    lhs.id() == ID_member || lhs.id() == ID_index ||
    lhs.id() == ID_byte_extract_little_endian ||
    lhs.id() == ID_byte_extract_big_endian || lhs.id() == ID_typecast)
  {
    return &lhs.operands().front();
  }
  return nullptr;
}

/// Calls \p f with the identifier of each variable that the lvalue \p lhs may
/// denote a part of.
static void
lvalue_roots(const exprt &lhs, const std::function<void(const irep_idt &)> &f)
{
  if(lhs.id() == ID_symbol)
    f(to_symbol_expr(lhs).identifier());
  else if(const exprt *object = part_of(lhs))
    lvalue_roots(*object, f);
  else if(lhs.id() == ID_if)
  {
    lvalue_roots(to_if_expr(lhs).true_case(), f);
    lvalue_roots(to_if_expr(lhs).false_case(), f);
  }
}

/// The variables that \p program assigns to, or takes the address of. Those
/// it does not are the same throughout the program.
static std::set<irep_idt>
assigned_or_address_taken(const goto_programt &program)
{
  std::set<irep_idt> result;
  const auto insert = [&result](const irep_idt &id) { result.insert(id); };
  const auto address_taken = [&insert](const exprt &expr)
  {
    if(expr.id() == ID_address_of)
      lvalue_roots(to_address_of_expr(expr).object(), insert);
  };
  for(const auto &instruction : program.instructions)
  {
    if(instruction.is_assign())
      lvalue_roots(instruction.assign_lhs(), insert);
    else if(instruction.is_function_call())
      lvalue_roots(instruction.call_lhs(), insert);
    else if(
      instruction.is_other() &&
      instruction.get_other().get_statement() == ID_array_equal &&
      instruction.get_other().operands().size() == 3)
    {
      // The other OTHER instructions only write through pointers, or make a
      // summary unknown.
      lvalue_roots(instruction.get_other().op2(), insert);
    }
    instruction.code().visit_pre(address_taken);
    if(instruction.has_condition())
      instruction.condition().visit_pre(address_taken);
  }
  return result;
}

/// The functions with a body in \p goto_functions that \p program calls
/// directly, in the order of the calls, with repetitions. These are the
/// calls that `goto_program_inline` can inline.
static std::vector<irep_idt> direct_callees_with_body(
  const goto_functionst &goto_functions,
  const goto_programt &program)
{
  std::vector<irep_idt> result;
  for(const auto &instruction : program.instructions)
  {
    if(
      !instruction.is_function_call() ||
      instruction.call_function().id() != ID_symbol)
    {
      continue;
    }
    const irep_idt &callee =
      to_symbol_expr(instruction.call_function()).identifier();
    const auto entry = goto_functions.function_map.find(callee);
    if(
      entry != goto_functions.function_map.end() &&
      entry->second.body_available())
    {
      result.push_back(callee);
    }
  }
  return result;
}

bool dfcc_originst::merge(const dfcc_originst &other)
{
  const std::size_t size = globals.size() + locals.size() + parameters.size();
  const bool was_unknown = unknown;
  globals.insert(other.globals.begin(), other.globals.end());
  locals.insert(other.locals.begin(), other.locals.end());
  parameters.insert(other.parameters.begin(), other.parameters.end());
  unknown |= other.unknown;
  return was_unknown != unknown ||
         size != globals.size() + locals.size() + parameters.size();
}

void dfcc_write_summariest::compute(const std::vector<irep_idt> &roots)
{
  std::vector<irep_idt> work = roots;
  std::set<irep_idt> seen(roots.begin(), roots.end());
  while(!work.empty())
  {
    const irep_idt id = work.back();
    work.pop_back();
    functions.push_back(id);
    for(const auto &callee :
        direct_callees_with_body(goto_functions, body_of(id)))
    {
      if(seen.insert(callee).second)
        work.push_back(callee);
    }
  }
  // Iterate to a fixpoint for recursive functions: summaries only grow.
  bool changed = true;
  while(changed)
  {
    changed = false;
    for(const auto &id : functions)
    {
      dfcc_write_summaryt summary = analyze(id);
      if(!(summary == summaries[id]))
      {
        summaries[id] = std::move(summary);
        changed = true;
      }
    }
  }
}

bool dfcc_write_summariest::has_pointers(const typet &type)
{
  auto entry = pointer_types.find(type);
  if(entry != pointer_types.end())
    return entry->second;
  // This does not recurse into the base type of a pointer, and only a
  // pointer can make a type refer to itself, so this terminates.
  bool result = false;
  if(type.id() == ID_pointer)
    result = true;
  else if(
    type.id() == ID_struct_tag || type.id() == ID_union_tag ||
    type.id() == ID_c_enum_tag)
  {
    result = has_pointers(follow_tags(type, ns));
  }
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    for(const auto &component : to_struct_union_type(type).components())
      result = result || has_pointers(component.type());
  }
  else if(type.id() == ID_array || type.id() == ID_vector)
    result = has_pointers(to_type_with_subtype(type).subtype());
  pointer_types[type] = result;
  return result;
}

bool dfcc_write_summariest::has_body(const irep_idt &id) const
{
  auto entry = goto_functions.function_map.find(id);
  return entry != goto_functions.function_map.end() &&
         entry->second.body_available();
}

const goto_programt &dfcc_write_summariest::body_of(const irep_idt &id) const
{
  return goto_functions.function_map.at(id).body;
}

bool dfcc_write_summariest::is_global(const irep_idt &id) const
{
  const symbolt *symbol;
  return !ns.lookup(id, symbol) && symbol->is_static_lifetime;
}

dfcc_write_summaryt dfcc_write_summariest::analyze(const irep_idt &id)
{
  const goto_functiont &function = goto_functions.function_map.at(id);
  variables.clear();
  current = dfcc_write_summaryt();
  stable_parameters.clear();
  const std::set<irep_idt> unstable = assigned_or_address_taken(function.body);
  for(std::size_t i = 0; i < function.parameter_identifiers.size(); ++i)
  {
    const irep_idt &parameter = function.parameter_identifiers[i];
    variables[parameter].parameters.insert(i);
    const symbolt *symbol;
    if(
      !unstable.count(parameter) && !ns.lookup(parameter, symbol) &&
      symbol->type.id() == ID_pointer)
    {
      stable_parameters.emplace(parameter, i);
    }
  }
  do
  {
    variables_changed = false;
    for(const auto &instruction : function.body.instructions)
      analyze(instruction);
  } while(variables_changed);
  return current;
}

void dfcc_write_summariest::analyze(
  const goto_programt::instructiont &instruction)
{
  if(instruction.is_assign())
    write(instruction.assign_lhs(), origins(instruction.assign_rhs()));
  else if(instruction.is_set_return_value())
    current.result.merge(origins(instruction.return_value()));
  else if(instruction.is_function_call())
    call(instruction);
  else if(instruction.is_other())
  {
    const codet &code = instruction.get_other();
    const irep_idt &statement = code.get_statement();
    if(
      statement == ID_array_set || statement == ID_array_copy ||
      statement == ID_array_replace || statement == ID_havoc_object)
    {
      dfcc_originst content;
      content.unknown = true;
      write_through(origins(code.op0()), content);
    }
    else if(statement == ID_array_equal && code.operands().size() == 3)
    {
      // Assigns whether the arrays are equal to the third operand.
      write(code.op2(), dfcc_originst{});
    }
    else if(
      statement == ID_expression || statement == ID_printf ||
      statement == ID_input || statement == ID_output ||
      statement == ID_nondet || statement == ID_asm || statement == ID_fence ||
      statement == ID_user_specified_predicate ||
      statement == ID_user_specified_parameter_predicates ||
      statement == ID_user_specified_return_predicates)
    {
      // The statements that `goto_symext::symex_other` ignores or only reads
      // (or records in the trace): they write nothing. goto-instrument runs
      // `remove_asm` before DFCC, and symex ignores the `asm` that remain.
    }
    else
    {
      // Writes the analysis does not know about, for example `cpp_delete`.
      current.unknown = true;
    }
  }
}

void dfcc_write_summariest::call(const goto_programt::instructiont &instruction)
{
  const exprt &function = instruction.call_function();
  const exprt &lhs = instruction.call_lhs();
  const dfcc_originst unknown = make_unknown();
  if(function.id() != ID_symbol)
  {
    current.unknown = true;
    if(lhs.is_not_nil())
      write(lhs, unknown);
    return;
  }
  const irep_idt &callee = to_symbol_expr(function).identifier();
  if(!has_body(callee))
  {
    // Built-ins write nothing but their result; any other function without
    // a body may write anything.
    if(!dfcc_is_cprover_function_symbol(callee))
      current.unknown = true;
    if(lhs.is_not_nil())
      write(lhs, unknown);
    return;
  }
  const dfcc_write_summaryt summary = summaries[callee];
  const auto &arguments = instruction.call_arguments();
  write_callee(callee, summary, arguments);
  if(lhs.is_not_nil())
    write(lhs, callee_result(summary, arguments));
}

void dfcc_write_summariest::write_callee(
  const irep_idt &callee,
  const dfcc_write_summaryt &summary,
  const exprt::operandst &arguments)
{
  current.globals.insert(summary.globals.begin(), summary.globals.end());
  for(const auto &entry : summary.global_members)
  {
    current.global_members[entry.first].insert(
      entry.second.begin(), entry.second.end());
  }
  current.unknown |= summary.unknown;
  for(const auto i : summary.parameters)
  {
    if(i < arguments.size())
      write_through(origins(arguments[i]), make_unknown());
    else
      current.unknown = true;
  }
  const auto &parameters =
    goto_functions.function_map.at(callee).parameter_identifiers;
  for(const auto &entry : summary.parameter_members)
  {
    const std::size_t i = entry.first;
    if(i < arguments.size() && i < parameters.size())
      write_members(arguments[i], ns.lookup(parameters[i]).type, entry.second);
    else
      current.unknown = true;
  }
}

dfcc_originst dfcc_write_summariest::callee_result(
  const dfcc_write_summaryt &summary,
  const exprt::operandst &arguments)
{
  dfcc_originst result;
  result.globals = summary.result.globals;
  result.unknown = summary.result.unknown || !summary.result.locals.empty();
  for(const auto i : summary.result.parameters)
  {
    if(i < arguments.size())
    {
      // The callee may have moved the pointer, so where it points to in a
      // local is not known.
      result.merge(with_positions(
        origins(arguments[i]),
        [](const irep_idt &, const typet &) { return typet{ID_nil}; }));
    }
    else
      result.unknown = true;
  }
  return result;
}

void dfcc_write_summariest::write_through(
  const dfcc_originst &target,
  const dfcc_originst &content)
{
  current.globals.insert(target.globals.begin(), target.globals.end());
  current.parameters.insert(target.parameters.begin(), target.parameters.end());
  current.unknown |= target.unknown;
  for(const auto &local : target.locals)
    variables_changed |= variables[local.first].merge(content);
}

void dfcc_write_summariest::write(
  const exprt &lhs,
  const dfcc_originst &content)
{
  if(write_member(lhs))
    return;
  write(lhs, content, lhs.type(), false);
}

/// The parts of a write to a member, see `member_written`.
struct member_writet
{
  /// The innermost object of the members and indices of the lvalue.
  const exprt *root = nullptr;
  /// The member of `root` that the lvalue is part of, if any.
  const member_exprt *member = nullptr;
  /// Whether each index on the way is a constant within the bounds of its
  /// array.
  bool bounded = true;
};

/// The member of an object that a write to \p lhs writes, see
/// `member_writet`.
static member_writet member_written(const exprt &lhs, const namespacet &ns)
{
  member_writet result;
  result.root = &lhs;
  while(result.root->id() == ID_member || result.root->id() == ID_index)
  {
    if(result.root->id() == ID_index)
    {
      const index_exprt &index = to_index_expr(*result.root);
      const auto size =
        index.array().type().id() == ID_array
          ? numeric_cast<mp_integer>(to_array_type(index.array().type()).size())
          : std::optional<mp_integer>{};
      const auto value =
        numeric_cast<mp_integer>(simplify_expr(index.index(), ns));
      result.bounded &=
        size.has_value() && value.has_value() && *value >= 0 && *value < *size;
    }
    result.member =
      result.root->id() == ID_member ? &to_member_expr(*result.root) : nullptr;
    result.root = &result.root->operands().front();
  }
  return result;
}

bool dfcc_write_summariest::write_member(const exprt &lhs)
{
  // Deeper members than the member of the object are not kept: the loop
  // assigns inference only takes members of variables and of dereferenced
  // pointers as targets, see `get_assigns_lhs`, and leaves out a member of a
  // member.
  const member_writet write = member_written(lhs, ns);
  if(write.member == nullptr)
    return false;
  // A write into an array member without a fixed size, such as a flexible
  // array member, may be beyond the member.
  if(write.member->type().id() == ID_array)
  {
    const auto size =
      numeric_cast<mp_integer>(to_array_type(write.member->type()).size());
    if(
      write.member->type().get_bool(ID_C_flexible_array_member) ||
      !size.has_value() || *size == 0)
    {
      return false;
    }
  }
  const irep_idt &name = write.member->get_component_name();
  if(write.root->id() == ID_symbol)
  {
    const irep_idt &id = to_symbol_expr(*write.root).identifier();
    if(!is_global(id))
      return false;
    current.global_members[id].insert(name);
    return true;
  }
  // What a parameter points to may be a dynamically allocated object, which
  // an index beyond the bounds of an array member writes beyond the member
  // of: CBMC only checks that such an index stays within the object.
  if(
    write.root->id() == ID_dereference && write.bounded &&
    to_dereference_expr(*write.root).pointer().id() == ID_symbol)
  {
    const auto entry = stable_parameters.find(
      to_symbol_expr(to_dereference_expr(*write.root).pointer()).identifier());
    if(entry == stable_parameters.end())
      return false;
    current.parameter_members[entry->second].insert(name);
    return true;
  }
  return false;
}

void dfcc_write_summariest::write_members(
  const exprt &argument,
  const typet &parameter_type,
  const std::set<irep_idt> &members)
{
  // The object the argument points to, if it is `&object` or a stable
  // parameter, so that the members the callee writes can be named here.
  std::optional<exprt> object;
  if(argument.type() == parameter_type)
  {
    if(argument.id() == ID_address_of)
      object = to_address_of_expr(argument).object();
    else if(
      argument.id() == ID_symbol &&
      stable_parameters.count(to_symbol_expr(argument).identifier()))
    {
      object = dereference_exprt{argument};
    }
  }
  if(!object.has_value())
  {
    write_through(origins(argument), make_unknown());
    return;
  }
  const struct_union_typet &type =
    to_struct_union_type(follow_tags(object->type(), ns));
  for(const auto &name : members)
  {
    INVARIANT(
      type.has_component(name),
      "the argument points to an object of the type of the parameter");
    write(
      member_exprt{*object, name, type.get_component(name).type()},
      make_unknown());
  }
}

void dfcc_write_summariest::write(
  const exprt &lhs,
  const dfcc_originst &content,
  const typet &written,
  bool reinterprets)
{
  dfcc_originst unknown_content = content;
  unknown_content.unknown = true;
  if(lhs.id() == ID_symbol)
  {
    const irep_idt &id = to_symbol_expr(lhs).identifier();
    if(is_global(id))
      current.globals.insert(id);
    else
    {
      variables_changed |=
        variables[id].merge(reinterprets ? unknown_content : content);
    }
  }
  else if(const exprt *object = part_of(lhs))
  {
    write(
      *object, content, written, reinterprets || may_reinterpret(lhs, written));
  }
  else if(lhs.id() == ID_dereference)
  {
    const dfcc_originst target = origins(to_dereference_expr(lhs).pointer());
    current.globals.insert(target.globals.begin(), target.globals.end());
    current.parameters.insert(
      target.parameters.begin(), target.parameters.end());
    current.unknown |= target.unknown;
    for(const auto &local : target.locals)
    {
      // At a position whose type does not fit, the write may put any bytes
      // anywhere in the local.
      const bool clobbers =
        reinterprets || (!fits(lhs.type(), local.second) &&
                         has_pointers(ns.lookup(local.first).type));
      variables_changed |=
        variables[local.first].merge(clobbers ? unknown_content : content);
    }
  }
  else if(lhs.id() == ID_if)
  {
    write(to_if_expr(lhs).true_case(), content, written, reinterprets);
    write(to_if_expr(lhs).false_case(), content, written, reinterprets);
  }
  else
    current.unknown = true;
}

bool dfcc_write_summariest::may_reinterpret(
  const exprt &lhs,
  const typet &written)
{
  const exprt &object = lhs.operands().front();
  if(!has_pointers(object.type()))
    return false;
  if(lhs.id() == ID_member)
  {
    // The members of a union overlap. A pointer written to one of them puts
    // the bytes of a pointer where the others have pointers, if anywhere.
    return is_union(object.type()) && written.id() != ID_pointer;
  }
  if(lhs.id() == ID_index)
    return false;
  if(
    lhs.id() == ID_byte_extract_little_endian ||
    lhs.id() == ID_byte_extract_big_endian)
  {
    return to_byte_extract_expr(lhs).offset() != 0 ||
           lhs.type() != object.type();
  }
  // A type cast.
  return lhs.type() != object.type();
}

bool dfcc_write_summariest::fits(const typet &type, const typet &view) const
{
  if(view.is_nil())
    return false;
  const typet &followed = follow_tags(view, ns);
  if(type == view || follow_tags(type, ns) == followed)
    return true;
  if(followed.id() == ID_struct)
  {
    const auto &components = to_struct_type(followed).components();
    return !components.empty() && fits(type, components.front().type());
  }
  if(followed.id() == ID_array || followed.id() == ID_vector)
    return fits(type, to_type_with_subtype(followed).subtype());
  return false;
}

dfcc_originst dfcc_write_summariest::object_origins(const exprt &object)
{
  dfcc_originst result;
  if(object.id() == ID_symbol)
  {
    const irep_idt &id = to_symbol_expr(object).identifier();
    if(is_global(id))
      result.globals.insert(id);
    else
      result.locals.emplace(id, object.type());
  }
  else if(
    object.id() == ID_member || object.id() == ID_index ||
    object.id() == ID_byte_extract_little_endian ||
    object.id() == ID_byte_extract_big_endian)
  {
    // `&compound.member` or `&compound[index]`: the position of an object of
    // the type of `object` if `&compound` is at a position that fits the type
    // of `compound`. A member of a union overlaps the others, and only a byte
    // extract of the whole object at offset 0 is the object.
    const exprt &compound = object.operands().front();
    const bool known =
      object.id() == ID_index ||
      (object.id() == ID_member && !is_union(compound.type())) ||
      (object.id() != ID_member && to_byte_extract_expr(object).offset() == 0 &&
       object.type() == compound.type());
    return with_positions(
      object_origins(compound),
      [&](const irep_idt &, const typet &view)
      {
        return known && fits(compound.type(), view) ? object.type()
                                                    : typet{ID_nil};
      });
  }
  else if(object.id() == ID_dereference)
    return origins(to_dereference_expr(object).pointer());
  else if(object.id() == ID_string_constant || object.id() == ID_constant)
  {
  }
  else
    result.unknown = true;
  return result;
}

dfcc_originst dfcc_write_summariest::origins(const exprt &expr)
{
  dfcc_originst result;
  if(expr.id() == ID_address_of)
    return object_origins(to_address_of_expr(expr).object());
  if(!has_pointers(expr.type()) && expr.id() != ID_typecast)
    return result;
  if(expr.id() == ID_symbol)
  {
    const irep_idt &id = to_symbol_expr(expr).identifier();
    if(is_global(id))
      result.unknown = true;
    else
      result = variables[id];
  }
  else if(expr.id() == ID_dereference)
    return loaded_origins(to_dereference_expr(expr));
  else if(expr.id() == ID_typecast)
  {
    const exprt &op = to_typecast_expr(expr).op();
    if(!has_pointers(expr.type()))
      return result;
    // A pointer made from an integer may point anywhere. A cast between
    // pointer types does not move the pointer.
    if(!has_pointers(op.type()))
      result.unknown = true;
    else
      result = origins(op);
  }
  else if(
    (expr.id() == ID_plus || expr.id() == ID_minus) &&
    expr.type().id() == ID_pointer)
  {
    return moved_origins(expr);
  }
  else if(
    expr.id() == ID_byte_extract_little_endian ||
    expr.id() == ID_byte_extract_big_endian ||
    expr.id() == ID_byte_update_little_endian ||
    expr.id() == ID_byte_update_big_endian || expr.id() == ID_union ||
    (expr.id() == ID_with && is_union(expr.type())))
  {
    return reinterpreted_origins(expr);
  }
  else if(expr.id() == ID_constant || expr.id() == ID_nil)
  {
  }
  else if(expr.id() == ID_if)
  {
    result = origins(to_if_expr(expr).true_case());
    result.merge(origins(to_if_expr(expr).false_case()));
  }
  else if(expr.id() == ID_side_effect || expr.id() == ID_nondet_symbol)
    result.unknown = true;
  else
  {
    // Member and index of a value, `with`, struct literals...: the pointers
    // in the result come from the operands.
    for(const auto &op : expr.operands())
      result.merge(origins(op));
  }
  return result;
}

dfcc_originst
dfcc_write_summariest::loaded_origins(const dereference_exprt &load)
{
  // A value loaded from memory: from the analysis' locals, or unknown.
  const dfcc_originst target = origins(load.pointer());
  dfcc_originst result;
  result.unknown =
    target.unknown || !target.globals.empty() || !target.parameters.empty();
  for(const auto &local : target.locals)
  {
    // At a position whose type does not fit, the bytes read as a pointer
    // may have been written as a value without pointers.
    if(fits(load.type(), local.second))
      result.merge(variables[local.first]);
    else
      result.unknown = true;
  }
  return result;
}

dfcc_originst dfcc_write_summariest::moved_origins(const exprt &arithmetic)
{
  // Pointer arithmetic moves by the size of the type the pointer points to.
  // Where it points to stays known only within a local that is an array of
  // that type, as CBMC only checks that a pointer stays within its object.
  dfcc_originst result;
  for(const auto &op : arithmetic.operands())
  {
    if(op.type().id() != ID_pointer)
      continue;
    const typet &pointee = to_pointer_type(op.type()).base_type();
    result.merge(with_positions(
      origins(op),
      [&](const irep_idt &local, const typet &view)
      {
        return view == pointee && element_type(ns.lookup(local).type) == pointee
                 ? view
                 : typet{ID_nil};
      }));
  }
  return result;
}

dfcc_originst dfcc_write_summariest::reinterpreted_origins(const exprt &expr)
{
  dfcc_originst result;
  if(
    expr.id() == ID_byte_extract_little_endian ||
    expr.id() == ID_byte_extract_big_endian)
  {
    // Only an extract of the whole object at offset 0 keeps the bytes where
    // they were; otherwise the bytes of a value without pointers may become
    // a pointer.
    const byte_extract_exprt &extract = to_byte_extract_expr(expr);
    if(extract.op().type() == expr.type() && extract.offset() == 0)
      return origins(extract.op());
  }
  else if(
    expr.id() == ID_byte_update_little_endian ||
    expr.id() == ID_byte_update_big_endian)
  {
    // As above, only an update of the whole object at offset 0.
    const byte_update_exprt &update = to_byte_update_expr(expr);
    if(update.value().type() == expr.type() && update.offset() == 0)
      return origins(update.value());
  }
  else if(expr.id() == ID_union)
  {
    // The members of a union overlap: a member other than a pointer may hold
    // a value without pointers where another member has a pointer.
    const exprt &value = to_union_expr(expr).op();
    if(value.type().id() == ID_pointer)
      return origins(value);
  }
  else
  {
    // As above, for an update of a member of a union.
    const with_exprt &with = to_with_expr(expr);
    if(
      with.operands().size() == 3 && with.new_value().type().id() == ID_pointer)
    {
      result = origins(with.old());
      result.merge(origins(with.new_value()));
      return result;
    }
  }
  result.unknown = true;
  return result;
}

/// Appends to \p body a write of a nondeterministic value to the whole object
/// that \p pointer points to, through a pointer to char, which the loop
/// assigns inference widens to the whole object. If \p pointer is the address
/// of a part of a variable, the write is through the address of the variable,
/// and if it is the address of a part of what a pointer points to, through
/// that pointer: the alias analysis that the inference uses cannot name what
/// the address of a member points to.
static void havoc_object(
  const exprt &pointer,
  const source_locationt &location,
  goto_programt &body)
{
  exprt object_pointer = pointer;
  const exprt &stripped = skip_typecast(pointer);
  if(stripped.id() == ID_address_of)
  {
    const exprt *root = &to_address_of_expr(stripped).object();
    while(const exprt *object = part_of(*root))
      root = object;
    if(root->id() == ID_symbol)
      object_pointer = address_of_exprt{*root};
    else if(root->id() == ID_dereference)
      object_pointer = to_dereference_expr(*root).pointer();
  }
  const dereference_exprt target{typecast_exprt::conditional_cast(
    object_pointer, pointer_type(char_type()))};
  body.add(goto_programt::make_assignment(
    target, side_effect_expr_nondett(target.type(), location), location));
}

/// Appends a write of a nondeterministic value to the object each pointer in
/// the value of \p value points to. Returns false if it cannot find them all.
static bool havoc_pointees(
  const exprt &value,
  dfcc_write_summariest &summaries,
  const namespacet &ns,
  const source_locationt &location,
  goto_programt &body)
{
  const typet &type = value.type();
  if(type.id() == ID_pointer)
  {
    havoc_object(value, location, body);
    return true;
  }
  if(!summaries.has_pointers(type))
    return true;
  if(type.id() == ID_struct_tag || type.id() == ID_struct)
  {
    for(const auto &component :
        to_struct_type(follow_tags(type, ns)).components())
    {
      if(!havoc_pointees(
           member_exprt(value, component), summaries, ns, location, body))
      {
        return false;
      }
    }
    return true;
  }
  return false;
}

/// The value of each parameter of a function, by its index: the parameter
/// itself in the body of the function, or the argument at a call.
using parameter_valuest = std::function<exprt(std::size_t)>;

/// The object that each parameter of a function points to, by its index, if
/// it is named exactly, as by the argument `&s` at a call.
using parameter_objectst = std::function<std::optional<exprt>(std::size_t)>;

/// The member of \p compound, a struct or union, called \p name.
static member_exprt
member_of(const exprt &compound, const irep_idt &name, const namespacet &ns)
{
  const struct_union_typet &type =
    to_struct_union_type(follow_tags(compound.type(), ns));
  INVARIANT(
    type.has_component(name), "summaries only name members of the type");
  return member_exprt{compound, name, type.get_component(name).type()};
}

/// An lvalue that contains \p part and that the loop assigns inference takes
/// as a target as it is: an index, or a member of a symbol or of what a
/// pointer in \p stable points to. \p part is a member of an object whose
/// members and indices lead to a symbol or to what such a pointer points to.
static exprt
target_containing(const exprt &part, const std::set<irep_idt> &stable)
{
  const exprt *target = &part;
  while(target->id() == ID_member)
  {
    const exprt &compound = to_member_expr(*target).compound();
    if(
      compound.id() == ID_symbol ||
      (compound.id() == ID_dereference &&
       to_dereference_expr(compound).pointer().id() == ID_symbol &&
       stable.count(
         to_symbol_expr(to_dereference_expr(compound).pointer()).identifier())))
    {
      break;
    }
    target = &compound;
  }
  INVARIANT(
    target->id() == ID_index || target->id() == ID_member,
    "the object of a part is reached through members and indices");
  return *target;
}

/// Appends to \p body a write of a nondeterministic value to each global
/// and to each object of a parameter that \p summary says its function may
/// write, where \p parameter gives the values of the parameters and
/// \p object the objects that they point to, if named exactly. Where the
/// function writes only members of an object, and that object is a global or
/// is named exactly, the write is to those members, or to the innermost
/// member or element containing them that the inference takes as a target
/// (see `target_containing`, for which \p stable are the pointers that point
/// to an object named exactly).
/// \return false if it cannot name all of the objects of the parameters,
///   in which case \p body has the writes to those that it can name
static bool add_writes(
  const dfcc_write_summaryt &summary,
  const parameter_valuest &parameter,
  const parameter_objectst &object,
  const std::set<irep_idt> &stable,
  dfcc_write_summariest &summaries,
  const namespacet &ns,
  const source_locationt &location,
  goto_programt &body)
{
  const auto havoc = [&](const exprt &target)
  {
    body.add(goto_programt::make_assignment(
      target, side_effect_expr_nondett(target.type(), location), location));
  };
  for(const auto &global : summary.globals)
    havoc(ns.lookup(global).symbol_expr());
  for(const auto &entry : summary.global_members)
  {
    if(summary.globals.count(entry.first))
      continue;
    const symbol_exprt global = ns.lookup(entry.first).symbol_expr();
    for(const auto &name : entry.second)
      havoc(member_of(global, name, ns));
  }
  bool complete = true;
  for(const auto i : summary.parameters)
    complete &= havoc_pointees(parameter(i), summaries, ns, location, body);
  for(const auto &entry : summary.parameter_members)
  {
    if(summary.parameters.count(entry.first))
      continue;
    const std::optional<exprt> pointee = object(entry.first);
    if(!pointee.has_value())
    {
      complete &=
        havoc_pointees(parameter(entry.first), summaries, ns, location, body);
      continue;
    }
    std::set<exprt> targets;
    for(const auto &name : entry.second)
      targets.insert(target_containing(member_of(*pointee, name, ns), stable));
    for(const auto &target : targets)
      havoc(target);
  }
  return complete;
}

/// The object that \p argument, a pointer of the type \p parameter_type,
/// points to, if it names it exactly: if it is the address of a variable, or
/// of a member or element of one or of what a pointer in \p stable points
/// to; or if it is a pointer in \p stable.
static std::optional<exprt> object_named(
  const exprt &argument,
  const typet &parameter_type,
  const std::set<irep_idt> &stable)
{
  if(argument.type() != parameter_type)
    return {};
  const auto is_stable = [&stable](const exprt &pointer)
  {
    return pointer.id() == ID_symbol &&
           stable.count(to_symbol_expr(pointer).identifier());
  };
  if(is_stable(argument))
    return dereference_exprt{argument};
  if(argument.id() != ID_address_of)
    return {};
  const exprt &object = to_address_of_expr(argument).object();
  const exprt *root = &object;
  while(root->id() == ID_member || root->id() == ID_index)
    root = &root->operands().front();
  if(
    root->id() == ID_symbol ||
    (root->id() == ID_dereference &&
     is_stable(to_dereference_expr(*root).pointer())))
  {
    return object;
  }
  return {};
}

/// A value of the result of a function with \p summary and \p return_type,
/// which may point to the objects that the result may point to, where
/// \p parameter gives the values of the parameters; or nothing if the
/// summary cannot name those objects.
static std::optional<exprt> result_value(
  const dfcc_write_summaryt &summary,
  const typet &return_type,
  const parameter_valuest &parameter,
  dfcc_write_summariest &summaries,
  const namespacet &ns,
  const source_locationt &location)
{
  exprt result = side_effect_expr_nondett(return_type, location);
  if(return_type.id() == ID_pointer && !summary.result.unknown)
  {
    // Choose among the objects the result may point into.
    std::vector<exprt> candidates;
    for(const auto &global : summary.result.globals)
    {
      candidates.push_back(typecast_exprt::conditional_cast(
        address_of_exprt(ns.lookup(global).symbol_expr()), return_type));
    }
    for(const auto i : summary.result.parameters)
    {
      const exprt value = parameter(i);
      if(value.type().id() != ID_pointer)
        return {};
      candidates.push_back(
        typecast_exprt::conditional_cast(value, return_type));
    }
    for(const auto &candidate : candidates)
    {
      result = if_exprt(
        side_effect_expr_nondett(bool_typet(), location), candidate, result);
    }
  }
  else if(summaries.has_pointers(return_type))
  {
    // A result whose pointers the summary cannot name.
    return {};
  }
  return result;
}

/// The functions that DFCC does not instrument and that \p program may call.
/// \param goto_functions: the functions \p program may call
/// \param program: the body to start from
/// \return the functions with a body in \p goto_functions that
///   `dfcc_is_cprover_function_symbol` accepts and that \p program calls,
///   directly or through the functions it calls. The walk follows the calls
///   in the bodies of instrumented and uninstrumented callees alike, as both
///   can be inlined.
static std::vector<irep_idt> uninstrumented_callees(
  const goto_functionst &goto_functions,
  const goto_programt &program)
{
  std::vector<irep_idt> result;
  std::set<irep_idt> seen;
  std::vector<const goto_programt *> work{&program};
  while(!work.empty())
  {
    const goto_programt &body = *work.back();
    work.pop_back();
    for(const auto &callee : direct_callees_with_body(goto_functions, body))
    {
      if(!seen.insert(callee).second)
        continue;
      if(dfcc_is_cprover_function_symbol(callee))
        result.push_back(callee);
      work.push_back(&goto_functions.function_map.at(callee).body);
    }
  }
  return result;
}

dfcc_write_summary_bodiest::dfcc_write_summary_bodiest(
  goto_functionst &goto_functions,
  const goto_programt &program,
  const namespacet &ns)
  : goto_functions(goto_functions), ns(ns), summaries(goto_functions, ns)
{
  const std::vector<irep_idt> roots =
    uninstrumented_callees(goto_functions, program);
  summaries.compute(roots);
  for(const auto &id : roots)
  {
    goto_functiont &function = goto_functions.function_map.at(id);
    goto_programt body;
    if(can_apply(id, function, body))
    {
      // Inlining leaves the calls of a function without a body in place, and
      // `apply` replaces them.
      summarized.insert(id);
      saved.emplace_back(id, std::move(function.body));
      function.body.clear();
      continue;
    }
    // The function keeps its body, but the inference may not see all of its
    // writes, so add those that the summary knows of.
    if(body.empty())
      continue;
    goto_programt original;
    original.copy_from(function.body);
    body.destructive_append(original);
    body.update();
    saved.emplace_back(id, std::move(function.body));
    function.body = std::move(body);
  }
}

bool dfcc_write_summary_bodiest::can_apply(
  const irep_idt &id,
  const goto_functiont &function,
  goto_programt &writes)
{
  const dfcc_write_summaryt &summary = summaries[id];
  const symbolt &symbol = ns.lookup(id);
  const parameter_valuest parameter = [&](std::size_t i) -> exprt
  {
    INVARIANT(
      i < function.parameter_identifiers.size(),
      "summaries only name parameters of the function");
    return ns.lookup(function.parameter_identifiers[i]).symbol_expr();
  };
  const parameter_objectst no_objects = [](std::size_t)
  { return std::optional<exprt>{}; };
  const bool complete = add_writes(
    summary, parameter, no_objects, {}, summaries, ns, symbol.location, writes);
  return !summary.unknown && complete &&
         result_value(
           summary,
           to_code_type(symbol.type).return_type(),
           parameter,
           summaries,
           ns,
           symbol.location)
           .has_value();
}

void dfcc_write_summary_bodiest::apply(goto_functiont &function)
{
  goto_programt &program = function.body;
  // The parameters of `function` that `program` does not assign to and does
  // not take the address of name the object they point to exactly.
  std::set<irep_idt> stable{
    function.parameter_identifiers.begin(),
    function.parameter_identifiers.end()};
  for(const auto &id : assigned_or_address_taken(program))
    stable.erase(id);
  for(auto it = program.instructions.begin(); it != program.instructions.end();
      ++it)
  {
    if(
      it->is_function_call() && it->call_function().id() == ID_symbol &&
      summarized.count(to_symbol_expr(it->call_function()).identifier()))
    {
      goto_programt writes = writes_at(*it, stable);
      // Keep the instruction, which may be the target of a jump.
      it->turn_into_skip();
      program.destructive_insert(std::next(it), writes);
    }
  }
}

goto_programt dfcc_write_summary_bodiest::writes_at(
  const goto_programt::instructiont &call,
  const std::set<irep_idt> &stable)
{
  const irep_idt &callee = to_symbol_expr(call.call_function()).identifier();
  const auto &parameters =
    goto_functions.function_map.at(callee).parameter_identifiers;
  const dfcc_write_summaryt &summary = summaries[callee];
  const symbolt &symbol = ns.lookup(callee);
  const source_locationt &location = symbol.location;
  const exprt::operandst &arguments = call.call_arguments();
  const auto parameter_type = [&](std::size_t i) -> const typet &
  {
    INVARIANT(
      i < parameters.size(), "summaries only name parameters of the function");
    return ns.lookup(parameters[i]).type;
  };
  // The values that inlining gives the parameters.
  const parameter_valuest parameter = [&](std::size_t i) -> exprt
  {
    if(i < arguments.size())
      return typecast_exprt::conditional_cast(arguments[i], parameter_type(i));
    return side_effect_expr_nondett(parameter_type(i), location);
  };
  const parameter_objectst object = [&](std::size_t i) -> std::optional<exprt>
  {
    if(i >= arguments.size())
      return {};
    return object_named(arguments[i], parameter_type(i), stable);
  };
  goto_programt writes;
  add_writes(
    summary, parameter, object, stable, summaries, ns, location, writes);
  const exprt &lhs = call.call_lhs();
  if(lhs.is_not_nil())
  {
    const auto value = result_value(
      summary,
      to_code_type(symbol.type).return_type(),
      parameter,
      summaries,
      ns,
      location);
    CHECK_RETURN(value.has_value());
    writes.add(goto_programt::make_assignment(
      lhs, typecast_exprt::conditional_cast(*value, lhs.type()), location));
  }
  return writes;
}

dfcc_write_summary_bodiest::~dfcc_write_summary_bodiest()
{
  for(auto &entry : saved)
    goto_functions.function_map.at(entry.first).body = std::move(entry.second);
}
