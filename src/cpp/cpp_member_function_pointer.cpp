/*******************************************************************\

Module: C++ Language Type Checking: pointers to member functions

Author: Michael Tautschnig (with Kiro)

\*******************************************************************/

/// \file
/// C++ Language Type Checking: the representation of pointers to member
/// functions (see cpp_member_function_pointer.h)

#include "cpp_member_function_pointer.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/symbol_table_base.h>

#include "cpp_typecheck.h"

#include <unordered_map>

bool two_word_member_function_pointers()
{
  return config.ansi_c.mode != configt::ansi_ct::flavourt::VISUAL_STUDIO;
}

bool is_member_function_pointer_type(const typet &type)
{
  return type.id() == ID_pointer && type.find(ID_to_member).is_not_nil() &&
         to_pointer_type(type).base_type().id() == ID_code;
}

/// True if \p irep is a pointer to member function type with the two-word
/// representation; it need not be a well-formed type (e.g., in a
/// template argument).
static bool is_two_word_member_function_pointer(const irept &irep)
{
  return irep.id() == ID_pointer && irep.find(ID_to_member).is_not_nil() &&
         irep.get_sub().size() == 1 && irep.get_sub().front().id() == ID_code &&
         irep.get_size_t(ID_width) == 2 * config.ansi_c.pointer_width;
}

void set_member_function_pointer_width(typet &type)
{
  if(is_member_function_pointer_type(type))
  {
    to_pointer_type(type).set_width(
      two_word_member_function_pointers() ? 2 * config.ansi_c.pointer_width
                                          : config.ansi_c.pointer_width);
  }
}

const irep_idt &member_function_pointer_tag_identifier()
{
  static const irep_idt identifier =
    "tag-" CPROVER_PREFIX "member_function_pointer";
  return identifier;
}

/// The type of the `ptr` member: a pointer to code of any type.
static pointer_typet function_address_type()
{
  return pointer_type(code_typet{{}, empty_typet{}});
}

struct_typet member_function_pointer_struct()
{
  struct_typet::componentt ptr{"ptr", function_address_type()};
  ptr.set_base_name("ptr");
  ptr.set_pretty_name("ptr");
  struct_typet::componentt adj{"adj", signed_size_type()};
  adj.set_base_name("adj");
  adj.set_pretty_name("adj");
  struct_typet result{{std::move(ptr), std::move(adj)}};
  result.set_tag(CPROVER_PREFIX "member_function_pointer");
  return result;
}

namespace
{
/// Rewrites types and expressions involving pointers to member functions
/// (see cpp_member_function_pointer.h). The results for subtrees that are
/// shared and do not depend on the enclosing function are cached.
class member_function_pointer_loweringt
{
public:
  member_function_pointer_loweringt(
    cpp_typecheckt &_cpp_typecheck,
    symbol_table_baset &_symbol_table)
    : cpp_typecheck(_cpp_typecheck),
      symbol_table(_symbol_table),
      tag(member_function_pointer_tag_identifier())
  {
  }

  /// True if \p irep involves a pointer to member function type.
  bool contains(const irept &irep);

  /// \p irep with pointers to member functions lowered. Temporaries that
  /// expressions with side effects need are local to \p function, which is
  /// empty outside function bodies.
  irept lower(const irept &irep, const irep_idt &function);

private:
  cpp_typecheckt &cpp_typecheck;
  symbol_table_baset &symbol_table;
  const struct_tag_typet tag;
  irep_idt function;
  std::size_t temporary_counter = 0;
  bool made_temporary = false;

  // keyed by the shared data of the irep, which the cache keeps alive
  std::unordered_map<const void *, std::pair<irept, bool>> contains_cache;
  std::unordered_map<const void *, std::pair<irept, irept>> lower_cache;

  irept lower_rec(const irept &irep);

  exprt lower_expr(const exprt &expr)
  {
    exprt result;
    static_cast<irept &>(result) = lower_rec(expr);
    return result;
  }

  typet lower_type(const typet &type)
  {
    typet result;
    static_cast<irept &>(result) = lower_rec(type);
    return result;
  }

  /// The lowering of \p expr when it is an operation on pointers to member
  /// functions, else nothing.
  std::optional<exprt> lower_operation(const exprt &expr);

  exprt null_value() const
  {
    return struct_exprt{
      {null_pointer_exprt{function_address_type()},
       from_integer(0, signed_size_type())},
      tag};
  }

  exprt ptr(const exprt &value) const
  {
    return member_exprt{value, "ptr", function_address_type()};
  }

  exprt adj(const exprt &value) const
  {
    return member_exprt{value, "adj", signed_size_type()};
  }

  /// \p value, or a temporary that \p block initializes to it if evaluating
  /// \p value has side effects.
  exprt evaluate_once(const exprt &value, code_blockt &block);

  /// \p result, preceded by the statements in \p block.
  static exprt
  with_statements(code_blockt block, exprt result, const typet &type);

  /// The adjustment that converting a pointer to member of the class of
  /// \p from to one of the class of \p to adds to `adj`.
  mp_integer conversion_offset(const typet &from, const typet &to);
};

bool member_function_pointer_loweringt::contains(const irept &irep)
{
  const void *key = &irep.read();
  auto entry = contains_cache.find(key);
  if(entry != contains_cache.end())
    return entry->second.second;

  bool result = is_two_word_member_function_pointer(irep);
  for(const auto &sub : irep.get_sub())
  {
    if(result)
      break;
    result = contains(sub);
  }
  for(const auto &named_sub : irep.get_named_sub())
  {
    if(result)
      break;
    result = contains(named_sub.second);
  }

  contains_cache.emplace(key, std::make_pair(irep, result));
  return result;
}

irept member_function_pointer_loweringt::lower(
  const irept &irep,
  const irep_idt &_function)
{
  function = _function;
  return lower_rec(irep);
}

irept member_function_pointer_loweringt::lower_rec(const irept &irep)
{
  if(!contains(irep))
    return irep;

  const void *key = &irep.read();
  auto entry = lower_cache.find(key);
  if(entry != lower_cache.end())
    return entry->second.second;

  const bool made_temporary_before = made_temporary;
  made_temporary = false;

  irept result;
  if(is_two_word_member_function_pointer(irep))
  {
    result = tag;
  }
  else if(auto operation = lower_operation(static_cast<const exprt &>(irep)))
  {
    result = std::move(*operation);
  }
  else
  {
    result = irep;
    auto &subs = result.get_sub();
    for(std::size_t i = 0; i < subs.size(); ++i)
    {
      if(contains(irep.get_sub()[i]))
        subs[i] = lower_rec(irep.get_sub()[i]);
    }
    for(const auto &named_sub : irep.get_named_sub())
    {
      if(contains(named_sub.second))
        result.add(named_sub.first) = lower_rec(named_sub.second);
    }
  }

  // a temporary is local to the function it is made for
  if(!made_temporary)
    lower_cache.emplace(key, std::make_pair(irep, result));
  made_temporary = made_temporary || made_temporary_before;

  return result;
}

exprt member_function_pointer_loweringt::evaluate_once(
  const exprt &value,
  code_blockt &block)
{
  if(function.empty() || !has_subexpr(value, ID_side_effect))
    return value;

  symbolt temporary{
    id2string(function) + "::$member_function_pointer" +
      std::to_string(++temporary_counter),
    value.type(),
    ID_cpp};
  temporary.base_name =
    "$member_function_pointer" + std::to_string(temporary_counter);
  temporary.location = value.find_source_location();
  temporary.is_lvalue = true;
  temporary.is_file_local = true;
  temporary.is_thread_local = true;
  const symbol_exprt symbol = temporary.symbol_expr();
  symbol_table.add(temporary);

  block.add(code_frontend_declt{symbol});
  block.add(code_frontend_assignt{symbol, value});
  made_temporary = true;
  return symbol;
}

exprt member_function_pointer_loweringt::with_statements(
  code_blockt block,
  exprt result,
  const typet &type)
{
  if(block.statements().empty())
    return result;

  source_locationt source_location = result.find_source_location();
  block.add(code_expressiont{std::move(result)});
  side_effect_exprt statement_expression{
    ID_statement_expression, type, source_location};
  statement_expression.add_to_operands(std::move(block));
  return std::move(statement_expression);
}

mp_integer member_function_pointer_loweringt::conversion_offset(
  const typet &from,
  const typet &to)
{
  const typet &from_class = static_cast<const typet &>(from.find(ID_to_member));
  const typet &to_class = static_cast<const typet &>(to.find(ID_to_member));
  if(
    from_class.id() != ID_struct_tag || to_class.id() != ID_struct_tag ||
    to_struct_tag_type(from_class).get_identifier() ==
      to_struct_tag_type(to_class).get_identifier())
  {
    return 0;
  }

  const struct_typet &from_struct =
    cpp_typecheck.follow_tag(to_struct_tag_type(from_class));
  const struct_typet &to_struct =
    cpp_typecheck.follow_tag(to_struct_tag_type(to_class));

  // [conv.mem]/2: from a base class B to a derived class D, the result refers
  // to the member in D's instance of B
  if(cpp_typecheck.subtype_typecast(to_struct, from_struct))
  {
    const auto offset =
      cpp_typecheck.base_subobject_offset(to_class, from_class);
    return offset.value_or(0);
  }

  // [expr.static.cast]/12: from D back to B
  if(cpp_typecheck.subtype_typecast(from_struct, to_struct))
  {
    const auto offset =
      cpp_typecheck.base_subobject_offset(from_class, to_class);
    return -offset.value_or(0);
  }

  // [expr.reinterpret.cast]/10: the representation is unchanged
  return 0;
}

std::optional<exprt>
member_function_pointer_loweringt::lower_operation(const exprt &expr)
{
  // [expr.unary.op]/3: `&C::f`
  if(expr.id() == ID_address_of && is_member_function_pointer_type(expr.type()))
  {
    exprt object = lower_expr(to_address_of_expr(expr).object());
    exprt function_address = typecast_exprt{
      address_of_exprt{std::move(object)}, function_address_type()};
    struct_exprt result{
      {std::move(function_address), from_integer(0, signed_size_type())}, tag};
    result.add_source_location() = expr.source_location();
    return std::move(result);
  }

  // [conv.mem]/1: the null member pointer value
  if(expr.is_constant() && is_member_function_pointer_type(expr.type()))
    return null_value();

  if(expr.id() == ID_typecast)
  {
    const exprt &op = to_typecast_expr(expr).op();

    // [conv.mem]/2, [expr.static.cast]/12, [expr.reinterpret.cast]/10
    if(is_member_function_pointer_type(expr.type()))
    {
      if(!is_member_function_pointer_type(op.type()))
      {
        // from a null pointer constant
        return null_value();
      }

      const mp_integer offset = conversion_offset(op.type(), expr.type());
      exprt value = lower_expr(op);
      if(offset == 0)
        return value;

      code_blockt block;
      value = evaluate_once(value, block);
      struct_exprt result{
        {ptr(value),
         plus_exprt{adj(value), from_integer(offset, signed_size_type())}},
        tag};
      result.add_source_location() = expr.source_location();
      return with_statements(std::move(block), std::move(result), tag);
    }

    // [conv.bool]/1: the null member pointer value converts to false
    if(is_member_function_pointer_type(op.type()) && expr.is_boolean())
    {
      return notequal_exprt{
        ptr(lower_expr(op)), null_pointer_exprt{function_address_type()}};
    }

    if(
      is_member_function_pointer_type(op.type()) &&
      expr.type().id() == ID_c_bool)
    {
      return typecast_exprt{
        notequal_exprt{
          ptr(lower_expr(op)), null_pointer_exprt{function_address_type()}},
        expr.type()};
    }
  }

  // [expr.eq]/4.4: equal if both are null or both designate the same
  // function with the same `this` adjustment (Itanium C++ ABI, section 2.3)
  if(
    (expr.id() == ID_equal || expr.id() == ID_notequal) &&
    (is_member_function_pointer_type(to_binary_expr(expr).op0().type()) ||
     is_member_function_pointer_type(to_binary_expr(expr).op1().type())))
  {
    auto operand = [this](const exprt &op)
    {
      return is_member_function_pointer_type(op.type()) ? lower_expr(op)
                                                        : null_value();
    };
    code_blockt block;
    const exprt lhs = evaluate_once(operand(to_binary_expr(expr).op0()), block);
    const exprt rhs = evaluate_once(operand(to_binary_expr(expr).op1()), block);
    exprt equal = and_exprt{
      equal_exprt{ptr(lhs), ptr(rhs)},
      or_exprt{
        equal_exprt{ptr(lhs), null_pointer_exprt{function_address_type()}},
        equal_exprt{adj(lhs), adj(rhs)}}};
    if(expr.id() == ID_notequal)
      equal = not_exprt{std::move(equal)};
    return with_statements(std::move(block), std::move(equal), bool_typet{});
  }

  // [expr.mptr.oper]/6: a call through a pointer to member function, which
  // the type checker made a call of its dereference with the object address
  // as first argument
  if(
    expr.id() == ID_side_effect &&
    to_side_effect_expr(expr).get_statement() == ID_function_call)
  {
    const exprt &function = to_side_effect_expr_function_call(expr).function();
    if(
      function.id() != ID_dereference ||
      !is_member_function_pointer_type(
        to_dereference_expr(function).pointer().type()))
    {
      return {};
    }
    const exprt &pointer = to_dereference_expr(function).pointer();
    const exprt::operandst &arguments =
      to_side_effect_expr_function_call(expr).arguments();
    if(arguments.empty())
      return {};

    code_blockt block;
    const exprt value = evaluate_once(lower_expr(pointer), block);
    const code_typet code_type =
      to_code_type(lower_type(to_pointer_type(pointer.type()).base_type()));
    dereference_exprt new_function{
      typecast_exprt{ptr(value), pointer_type(code_type)}};
    new_function.add_source_location() = function.source_location();

    exprt::operandst new_arguments;
    new_arguments.reserve(arguments.size());
    for(const auto &argument : arguments)
      new_arguments.push_back(lower_expr(argument));
    // `this`: the object address, adjusted by `adj`
    const typet this_type = new_arguments.front().type();
    new_arguments.front() = typecast_exprt{
      plus_exprt{
        typecast_exprt{new_arguments.front(), pointer_type(char_type())},
        adj(value)},
      this_type};

    side_effect_expr_function_callt call =
      to_side_effect_expr_function_call(expr);
    call.function() = std::move(new_function);
    call.arguments() = std::move(new_arguments);
    call.type() = lower_type(expr.type());
    const typet type = call.type();
    return with_statements(std::move(block), std::move(call), type);
  }

  return {};
}
} // namespace

void cpp_typecheckt::lower_member_function_pointers()
{
  if(!two_word_member_function_pointers())
    return;

  member_function_pointer_loweringt lowering{*this, symbol_table};

  std::vector<irep_idt> to_lower;
  for(const auto &entry : symbol_table.symbols)
  {
    if(
      lowering.contains(entry.second.type) ||
      lowering.contains(entry.second.value))
    {
      to_lower.push_back(entry.first);
    }
  }

  if(to_lower.empty())
    return;

  for(const auto &identifier : to_lower)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(identifier);
    const irep_idt function =
      symbol.type.id() == ID_code && !symbol.is_type ? symbol.name : irep_idt{};
    static_cast<irept &>(symbol.type) = lowering.lower(symbol.type, {});
    static_cast<irept &>(symbol.value) = lowering.lower(symbol.value, function);
  }

  if(!symbol_table.has_symbol(member_function_pointer_tag_identifier()))
  {
    type_symbolt tag_symbol{
      member_function_pointer_tag_identifier(),
      member_function_pointer_struct(),
      ID_cpp};
    tag_symbol.base_name = CPROVER_PREFIX "member_function_pointer";
    tag_symbol.pretty_name = tag_symbol.base_name;
    symbol_table.add(tag_symbol);
  }
}
